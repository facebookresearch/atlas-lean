# Asymptotics of the plug-in exchangeable weight

Let `ι` and `𝒳` be finite, `P` a
probability distribution on the words `ι → 𝒳` with exchangeable weight `λ = λ_ℰ(P)`, and
`X 0, X 1, …` independent random words with law `P`. Let `P̂_n` be the empirical distribution of
`X 0, …, X (n - 1)` and `λ̂_n = λ_ℰ(P̂_n)` the plug-in estimator. Let `Z` be the multinomial
Gaussian limit of `√n (P̂_n - P)`, the centred Gaussian vector in `ℝ^(ι → 𝒳)` with covariance
`C = diag(P) - P Pᵀ`, realised as the identity under `multivariateGaussian 0 C`, and for an orbit
`z` of the words under the permutations of the coordinates let `C_z` be the set of minimizers of
`P` in `z`. Then:
* `√n (λ̂_n - λ)` converges in distribution to `∑_z |z| · min_{x ∈ C_z} Z x`, the sum over the
  orbits;
* if every orbit has a unique minimizer, this limit has the centred normal law of variance
  `∑_z |z|² · min_{x ∈ z} P x - λ²` (the point mass at `0` when the variance is `0`), and the
  bootstrap is consistent: for almost every realisation of the observations, the law of
  `√n (λ̂*_n - λ̂_n)` given them, where `λ̂*_n` is the plug-in estimator of a resample of size `n`
  drawn with replacement from `X 0, …, X (n - 1)` (the law under `bootstrapMeasure`), converges in
  distribution to the same limit.

For `n = 0` the empirical distribution is, by convention, the point mass at the first
observation; the factor `√0 = 0` makes both statistics `0` there.

A. Pearson and M. E. Lladser, *On contamination of symbolic datasets*,
arXiv:2002.05592 (2020), Theorem 4.1, Corollary 4.2 (whose variance
`∑_z |z|² m_z (1 - m_z) - ∑_{z ≠ z'} |z| |z'| m_z m_{z'}`, with `m_z = min_{x ∈ z} P x`, is the one
here) and Corollary 4.5, which states the consistency of the bootstrap as convergence in
probability of the bootstrap distribution function at each point.
