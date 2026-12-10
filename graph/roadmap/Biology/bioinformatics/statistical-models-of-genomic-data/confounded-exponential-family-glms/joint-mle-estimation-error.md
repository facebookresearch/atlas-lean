# Estimation error of the joint maximum likelihood estimate

Fix a regular exponential family
`F` and constants `C > 1`, `ν > 0` and `δ > 1`. There is a constant `K`, which may depend on these
but not on the numbers `d` of covariates and `r` of confounders, nor on `n`, `p`, `s`, the model or
the estimator, with the following property. Let a sample of size `n` with `p` genes satisfy the
sampling model (`IsConfoundedSample`) and Assumptions 1–3 with the constants `C` and `ν`, the
sparsity `s` and the probability `ι` of Assumption 1, and let `n p ≥ 3`. Let `Θ̂₀` be any estimator
that is feasible for the joint maximum likelihood problem (3.4) at every outcome
(`IsJointMLEFeasible`) and whose likelihood is at least that of the truth,
`L(Θ̂₀) ≤ L(Θ*)` (`negLogLik`), whenever `Θ* ∈ R_C^(n×p)`. Then, outside an event of probability
at most `(n + p)^(-δ) + (n p)^(-δ) + (1 - ι)`,
`‖Θ̂₀ - Θ*‖_F ≤ K √((d + r) max(n, p, δ³))` and
`‖(Θ̂₀)_j - Θ*_j‖₂ ≤ K √((d + r) max(n, δ³))` for every column `j`.
Here `1 - ι` bounds the probability that `Θ*` leaves `R_C^(n×p)` (Assumption 1), and the
probability of the exceptional event is its outer measure, so no measurability of `Θ̂₀` is
assumed.

## Sources

- J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models with unmeasured confounders", arXiv:2309.07261v5, Section 3.1, Theorem 2, and Appendix B.1.
