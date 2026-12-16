# Signature-mixture disease hazard with Gaussian-process loadings

For `N` individuals,
`D` diseases, `K` signatures, `T` discrete ages and `P` covariates per individual, this
specification gives independent signature effect vectors `Γ_k ~ N(0, σ_γ² I)`. Given these
vectors, the loading-logit trajectory `λ_ik` on the age grid is Gaussian with constant mean
`r_k + ∑ p, Γ_k p * g_i p`, where `r_k` is the signature reference and `g_i` contains the
individual's polygenic scores, sex and genetic principal components. The signature–disease
logit trajectory `φ_kd` is Gaussian with constant mean `log(p_d / (1 - p_d)) + ψ_kd` at every
age, where `p_d` is the disease's baseline prevalence in `(0, 1)` and `ψ_kd` is the
time-independent association.
The two Gaussian-process covariances on the grid have their own amplitude `α` and positive
length scale `ℓ`, with entries `α² * exp (-(t-u)² / (2ℓ²))`. The age indices are zero-based;
shifting them all by one leaves their differences unchanged.

At a realized pair of logit arrays, the conditional first-onset probability for an individual
still at risk of disease `d` at age `t` is `κ * ∑ k, θ_ikt * sigmoid(φ_kdt)`, where
`θ_ikt` is the softmax of `λ_i·t` over the signatures and `sigmoid(x) = 1/(1+exp(-x))`.
The calibration `κ` is common to all indices. The conditional law takes realizations for which
this formula lies in `[0, 1]` at every index, without truncating the formula. Given the
loadings and disease logits, the law of the first onsets for each individual is the product
across diseases. Derived here: represent each disease's onset by the first success of
independent age-indexed Bernoulli trials with the specified hazard, with the final index
`T` denoting no onset on the grid.

## Sources

- S. M. Urbut, Y. Ding, T. Nakao et al., *A Bayesian framework for longitudinal EHR and genetic discovery*, Nature (2026), Methods overview, equations (1)–(4), and Methods, Mathematical formulation, doi:10.1038/s41586-026-10780-5. This specification specializes the reference and prevalence baselines to constants over age.
