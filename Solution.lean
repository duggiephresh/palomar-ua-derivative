module

public import Mathlib

/-!
# Solution: two Ufnarovski–Åhlander conjectures are false

Self-contained proof (Mathlib only). The definitions are copied verbatim from `Challenge.lean`.

* `ad_prime`, `ad_mul`: `ad` is the arithmetic derivative. Leibniz follows from
  `primeFactorsList (a·b) ~ primeFactorsList a ++ primeFactorsList b` and `p ∣ a ⇒ ab/p = (a/p)·b`.
* `adQ_div`: if `a/b = n/d` in lowest terms then `a = kn`, `b = kd`, and by Leibniz
  `D(kn)·kd − kn·D(kd) = k²(D(n)·d − n·D(d))`.
* Witness: `1945086 = 2·3·11·13·2267` (factorisation by Mathlib's `Nat.primeFactorsList` simproc), so
  `D(1945086) = 1948211 = 1945086 + 5^5`, and `D(5^5) = 5^5`, giving `D(1945086/3125) = 1`.
-/

@[expose] public section

namespace UADerivative

/-- The arithmetic derivative on `ℕ`: `D(n) = Σ n/p` over the prime factors of `n` counted with multiplicity. -/
def ad (n : ℕ) : ℕ := (n.primeFactorsList.map (fun p => n / p)).sum

/-- The arithmetic derivative on positive rationals, via the reduced numerator and denominator. -/
def adQ (x : ℚ) : ℚ :=
  ((ad x.num.natAbs : ℚ) * x.den - (x.num.natAbs : ℚ) * ad x.den) / (x.den : ℚ) ^ 2

theorem ad_zero : ad 0 = 0 := by simp [ad]

theorem ad_one : ad 1 = 0 := by simp [ad]

/-- `D(p) = 1` for primes `p`. -/
theorem ad_prime {p : ℕ} (hp : p.Prime) : ad p = 1 := by
  simp [ad, Nat.primeFactorsList_prime hp, Nat.div_self hp.pos]

/-- The Leibniz rule `D(ab) = D(a)·b + a·D(b)`. -/
theorem ad_mul (a b : ℕ) : ad (a * b) = ad a * b + a * ad b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [ad]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [ad]
  unfold ad
  rw [((Nat.perm_primeFactorsList_mul ha.ne' hb.ne').map (fun p => a * b / p)).sum_eq,
    List.map_append, List.sum_append]
  congr 1
  · rw [← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    exact (Nat.div_mul_right_comm (Nat.dvd_of_mem_primeFactorsList hp) b).symm
  · rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    exact Nat.mul_div_assoc a (Nat.dvd_of_mem_primeFactorsList hp)

/-- `adQ` is the quotient rule `(D(a)·b − a·D(b))/b²` for any representation `a/b`, `a, b > 0`. -/
theorem adQ_div (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    adQ ((a : ℚ) / b) = ((ad a : ℚ) * b - (a : ℚ) * ad b) / (b : ℚ) ^ 2 := by
  obtain ⟨c, hca, hcb⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den (a : ℤ)
    (d := (b : ℤ)) (by exact_mod_cast hb.ne')
  push_cast at hca hcb
  set x : ℚ := (a : ℚ) / b with hx
  have hxpos : 0 < x := by positivity
  have hnum : 0 < x.num := Rat.num_pos.mpr hxpos
  have hden : 0 < x.den := x.den_pos
  have hc : 0 < c := by
    have : (0 : ℤ) < c * x.den := by rw [← hcb]; exact_mod_cast hb
    exact pos_of_mul_pos_left this (by exact_mod_cast hden.le)
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, c = k := ⟨c.toNat, (Int.toNat_of_nonneg hc.le).symm⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, x.num = n := ⟨x.num.toNat, (Int.toNat_of_nonneg hnum.le).symm⟩
  have hnA : x.num.natAbs = n := by rw [hn]; rfl
  rw [hn] at hca
  have ha' : a = k * n := by exact_mod_cast hca
  have hb' : b = k * x.den := by exact_mod_cast hcb
  have hk : 0 < k := by exact_mod_cast hc
  unfold adQ
  rw [hnA, ha', hb', ad_mul, ad_mul]
  push_cast
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have hd' : (x.den : ℚ) ≠ 0 := by exact_mod_cast hden.ne'
  field_simp
  ring

/-- `1945086 = 2·3·11·13·2267`, so `D(1945086) = 1945086·(1/2 + 1/3 + 1/11 + 1/13 + 1/2267) = 1948211`. -/
theorem ad_1945086 : ad 1945086 = 1948211 := by simp [ad, Nat.primeFactorsList_ofNat]

/-- `D(5^5) = 5·5^4 = 5^5`. -/
theorem ad_3125 : ad 3125 = 3125 := by simp [ad, Nat.primeFactorsList_ofNat]

/-- **Ufnarovski–Åhlander Conjecture 13 is false**: for some prime `p` the equation `n′ = n + p^p` has a natural
solution `n` that is not of the form `q·p^p` with `q` prime. -/
theorem disproof_conj13 : ∃ p : ℕ, p.Prime ∧ ∃ n : ℕ, ad n = n + p ^ p ∧
    ¬ ∃ q : ℕ, q.Prime ∧ n = q * p ^ p := by
  refine ⟨5, by norm_num, 1945086, by rw [ad_1945086]; norm_num, ?_⟩
  rintro ⟨q, -, hq⟩
  omega

/-- **Ufnarovski–Åhlander Conjecture 12 is false**: `x′ = 1` has a positive rational solution that is not a prime. -/
theorem disproof_conj12 : ∃ x : ℚ, 0 < x ∧ adQ x = 1 ∧ ¬ ∃ p : ℕ, p.Prime ∧ x = p := by
  refine ⟨(1945086 : ℕ) / (3125 : ℕ), by norm_num, ?_, ?_⟩
  · rw [adQ_div _ _ (by norm_num) (by norm_num), ad_1945086, ad_3125]; norm_num
  · rintro ⟨p, -, hp⟩
    rw [div_eq_iff (by norm_num)] at hp
    have h : (1945086 : ℕ) = p * 3125 := by exact_mod_cast hp
    omega

end UADerivative

end
