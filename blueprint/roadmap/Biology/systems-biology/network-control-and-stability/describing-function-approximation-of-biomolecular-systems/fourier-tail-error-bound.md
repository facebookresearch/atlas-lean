# Theorem 1 (Fourier tail bound for describing function approximations)

Let `f : ℝ → ℝ` be periodic with frequency `ω₀ > 0` (period `T = 2π / ω₀`)
whose total variation over one period `[-T/2, T/2]` is at most `V`. Then the
mean-square error of the truncation to the first `m ≥ 1` harmonics satisfies
`εₘ² = ‖f - fₘ‖₂² ≤ V² / (π ω₀ m)`. In particular the describing-function
(first-harmonic) error obeys `ε₁² ≤ V² / (π ω)`.
The bound `V : ℝ≥0` is finite, so the hypothesis is the source's
bounded-variation setting, in which the Fourier integrals are genuine.

The total variation is Mathlib's `eVariationOn` over `[-T/2, T/2]`, the supremum over finite
partitions of the sums of `|f(x_{k+1}) - f(x_k)|`.

## Sources

- C. R. Giardina and P. M. Chirlian, "Bounds on the truncation error of periodic signals", IEEE Transactions on Circuit Theory 19(2) (1972), 206–207, the bound itself; A. Dey and S. Sen, "Describing function-based approximations of biomolecular systems", IET Systems Biology 12(3) (2018), https://doi.org/10.1049/iet-syb.2017.0026, PMCID PMC8687285, Section 3, Definition 1 and Theorem 1, which quotes it.
