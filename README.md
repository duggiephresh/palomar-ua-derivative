# Palomar package: two Ufnarovski–Åhlander conjectures on the arithmetic derivative are false

**Statement.** V. Ufnarovski and B. Åhlander, *How to differentiate a number*, J. Integer Sequences 6 (2003),
Article 03.3.3, conjecture:

- **Conjecture 12.** "The equation x′ = 1 has only primes as positive rational solutions."
- **Conjecture 13.** "Let p be a prime. The equation n′ = n + p^p has no natural solutions except n = q·p^p, where q
  is a prime."

Both are false. n = 1945086 = 2·3·11·13·2267 has n′ = 1948211 = n + 5^5, and 5 ∤ n, so n ≠ q·5^5. Since
(5^5)′ = 5^5, x = 1945086/3125 has x′ = (1948211·3125 − 1945086·3125)/3125² = 1, and x is not an integer.

## Files

- `Challenge.lean`: the definitions and five statements, with `sorry`.
  - `UADerivative.ad`: D(n) = Σ n/p over the prime factors of n with multiplicity (computable).
  - `UADerivative.adQ`: the extension to ℚ>0 through reduced numerator and denominator.
  - `UADerivative.ad_prime`, `UADerivative.ad_mul`: D(p) = 1 and the Leibniz rule, so `ad` is the arithmetic
    derivative.
  - `UADerivative.adQ_div`: `adQ (a/b) = (D(a)·b − a·D(b))/b²` for all a, b > 0, so `adQ` is the UÅ extension.
  - `UADerivative.disproof_conj13`, `UADerivative.disproof_conj12`: the negations.
- `Solution.lean`: a self-contained proof (Mathlib only). Axioms: `propext`, `Classical.choice`, `Quot.sound`. No
  `sorry`, no `native_decide`.
- `comparator.json`, `formalization.yaml`: Palomar registry metadata (formalization.yaml v0.4).

Build: `lake exe cache get && lake build` (Lean 4 v4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
The build takes well under a minute once Mathlib is cached.

## Credit

The counterexample and the Lean code were produced by AI agents (Claude, Anthropic) in a project run by Doug Phillips,
who set the goals and directed the work but did not independently verify the mathematics. Correctness rests on Lean's
kernel.
