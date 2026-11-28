module

public import Mathlib

/-!
# Two conjectures of Ufnarovski–Åhlander on the arithmetic derivative are false

The **arithmetic derivative** `D : ℕ → ℕ` is determined by `D(p) = 1` for primes `p` and the Leibniz rule
`D(ab) = D(a)·b + a·D(b)` (so `D(0) = D(1) = 0`). It extends to positive rationals by
`D(a/b) = (D(a)·b − a·D(b))/b²`, which is well defined.

V. Ufnarovski and B. Åhlander, *How to differentiate a number*, J. Integer Sequences 6 (2003), Article 03.3.3, state:

* **Conjecture 12.** "The equation x′ = 1 has only primes as positive rational solutions."
* **Conjecture 13.** "Let p be a prime. The equation n′ = n + p^p has no natural solutions except n = q·p^p, where q
  is a prime."

Both fail at one witness: `n = 1945086 = 2·3·11·13·2267` has `D(n) = 1948211 = n + 5^5`, and `5 ∤ n`, so `n` is not
`q·5^5`. Dividing, `x = 1945086/3125` has `D(x) = 1` and is not an integer, let alone a prime.

## Encoding

* `ad n` is `Σ n/p` over the prime factors `p` of `n` listed with multiplicity (`Nat.primeFactorsList`), i.e.
  `n · Σ_p v_p(n)/p`. It is computable. `ad_prime` and `ad_mul` show it is the arithmetic derivative.
* `adQ x` applies the quotient formula to the reduced form `x.num.natAbs / x.den`; it is meant for `x > 0`.
  `adQ_div` shows it agrees with `(D(a)·b − a·D(b))/b²` for every representation `x = a/b` with `a, b > 0`.
-/

@[expose] public section

namespace UADerivative

/-- The arithmetic derivative on `ℕ`: `D(n) = Σ n/p` over the prime factors of `n` counted with multiplicity. -/
def ad (n : ℕ) : ℕ := (n.primeFactorsList.map (fun p => n / p)).sum

/-- The arithmetic derivative on positive rationals, via the reduced numerator and denominator. -/
def adQ (x : ℚ) : ℚ :=
  ((ad x.num.natAbs : ℚ) * x.den - (x.num.natAbs : ℚ) * ad x.den) / (x.den : ℚ) ^ 2

/-- `D(p) = 1` for primes `p`. -/
theorem ad_prime {p : ℕ} (hp : p.Prime) : ad p = 1 := by
  sorry

/-- The Leibniz rule `D(ab) = D(a)·b + a·D(b)`. -/
theorem ad_mul (a b : ℕ) : ad (a * b) = ad a * b + a * ad b := by
  sorry

/-- `adQ` is the quotient rule `(D(a)·b − a·D(b))/b²` for any representation `a/b`, `a, b > 0`. -/
theorem adQ_div (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    adQ ((a : ℚ) / b) = ((ad a : ℚ) * b - (a : ℚ) * ad b) / (b : ℚ) ^ 2 := by
  sorry

/-- **Ufnarovski–Åhlander Conjecture 13 is false**: for some prime `p` the equation `n′ = n + p^p` has a natural
solution `n` that is not of the form `q·p^p` with `q` prime. -/
theorem disproof_conj13 : ∃ p : ℕ, p.Prime ∧ ∃ n : ℕ, ad n = n + p ^ p ∧
    ¬ ∃ q : ℕ, q.Prime ∧ n = q * p ^ p := by
  sorry

/-- **Ufnarovski–Åhlander Conjecture 12 is false**: `x′ = 1` has a positive rational solution that is not a prime. -/
theorem disproof_conj12 : ∃ x : ℚ, 0 < x ∧ adQ x = 1 ∧ ¬ ∃ p : ℕ, p.Prime ∧ x = p := by
  sorry

end UADerivative

end
