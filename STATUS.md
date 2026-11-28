# STATUS (2026-11-28)

Local only: git repo initialised, no remote, nothing pushed or submitted.

## Build

`lake build` passes (Lean 4 v4.36.0, Mathlib fc4f59e5, packages cloned from ../palomar-odd-length/.lake/packages,
no Mathlib rebuild). Challenge: 5 expected `sorry` warnings. Solution: no warnings, no `sorry`, no `native_decide`.

## Axioms (`#print axioms`, against Solution)

- `UADerivative.ad_prime`: propext, Classical.choice, Quot.sound
- `UADerivative.ad_mul`: propext, Classical.choice, Quot.sound
- `UADerivative.adQ_div`: propext, Classical.choice, Quot.sound
- `UADerivative.disproof_conj13`: propext, Classical.choice, Quot.sound
- `UADerivative.disproof_conj12`: propext, Classical.choice, Quot.sound

Sanity `#eval`: `ad 1945086 = 1948211`, `adQ (1945086/3125) = 1`.

## Notes and simplifications

- `ad n = Σ_{p ∈ primeFactorsList n} n / p` (natural-number division, exact since p ∣ n). Computable.
- The factorisation 1945086 = 2·3·11·13·2267 and 3125 = 5^5 are discharged by Mathlib's `Nat.primeFactorsList_ofNat`
  simproc (via `simp`), not by `decide`; this is a kernel-checked proof, no `native_decide`.
- `adQ` is defined on all of ℚ via `x.num.natAbs` and `x.den`; only meaningful for x > 0, which the statement assumes.
- The quotient-rule agreement `adQ_div` is proved in general (all a, b > 0), not just on the witness.
- Not done: no literature/novelty check that this counterexample is new (e.g. OEIS or later papers on UÅ conjectures).
- `comparator.json` lists `ad` and `adQ` as `definition_names`; the comparator was not run locally.
