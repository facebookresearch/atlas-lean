# Matching retained eigenpairs gives the mean and null variance of the truncated estimator

Truncated-SVD local heritability and its coupled multi-locus corrections under Gaussian
summary-effect models. Let `n > 0`. At one locus let `V` and `V̂` be `p × p` positive semidefinite
matrices with unit diagonal, `β ∈ ℝᵖ` with `0 ≤ h ≤ 1`, where `h = βᵀVβ` is the source's `h²`, and
let the summary-effect vector `B` be Gaussian with mean `Vβ` and covariance `(1 − h)V/n`. The
orthonormal eigenbasis `u₀, …, u_{p−1}` of `V̂` is complete, with eigenvalues `ŵᵢ` decreasing; only
its first `k` directions are used, where `k ≤ p`, `k < rank V̂`, `n ≠ k` and `ŵᵢ > 0` for `i < k`.
With `g` the truncated form of `B` and `A` the truncated precision, `bᵀAb` is the truncated form of
`b`, the estimator built from `A` is `(n g − k)/(n − k)`, `g` has a finite second moment, and
`E[(uᵢ·B)²/ŵᵢ] = ((1 − h)uᵢᵀVuᵢ/n + (uᵢ·Vβ)²)/ŵᵢ` for `i < k`. If `Vuᵢ = wᵢuᵢ` for `i < k`, this
equals `((1 − h)wᵢ/n + wᵢ²(uᵢ·β)²)/ŵᵢ`, which is `wᵢ/(nŵᵢ)` when `β = 0`. If also `ŵᵢ = wᵢ` for
`i < k`, then with `S = ∑_{i<k} wᵢ(uᵢ·β)²`, `E[g] = k(1 − h)/n + S`, `0 ≤ S ≤ h`, and the corrected
estimator has mean `(nS − kh)/(n − k)`, which is `h` when `S = h`; if moreover `β = 0`, the
uncorrected statistic has variance `2k/n²` and the corrected estimator `2k/(n − k)²`.

If `δ, η ≥ 0`, `|uᵢᵀVuᵢ/ŵᵢ − 1| ≤ δ` and `|uᵢ·Vβ − ŵᵢ(uᵢ·β)| ≤ η` for `i < k`, then with
`Ŝ = ∑_{i<k} ŵᵢ(uᵢ·β)²` and `τ = k(1 − h)δ/n + ∑_{i<k} η(2|uᵢ·β| + η/ŵᵢ)`,
`|E[g] − (k(1 − h)/n + Ŝ)| ≤ τ` and `|E[(n g − k)/(n − k)] − (nŜ − kh)/(n − k)| ≤ |n/(n − k)| τ`.
For `m` loci, let locus `i` carry `Vᵢ`, `V̂ᵢ`, `βᵢ`, `kᵢ`, eigenvalues `wᵢⱼ` and eigenvectors `uᵢⱼ`
as above, with `n ≠ ∑ᵢ kᵢ`; genotype vectors `Xᵢ` with mean zero, covariance `Vᵢ` and finite second
moments, pairwise independent and each independent of a residual `ε` with finite second moment;
phenotype `y = ∑ᵢ βᵢ·Xᵢ + ε` with variance `1`; `hᵢ = βᵢᵀVᵢβᵢ` and `H = ∑ᵢ hᵢ`; and pairwise
independent Gaussian summary vectors `Bᵢ` with mean `Vᵢβᵢ`, covariance `(1 − H)Vᵢ/n` and truncated
forms `gᵢ`. Then `βᵢ·Xᵢ` has variance `hᵢ`, `Var y = H + Var ε`, `Var ε = 1 − H`, `0 ≤ H ≤ 1`, each
`gᵢ` has a finite second moment, and with `T = (n∑ᵢgᵢ − ∑ᵢkᵢ)/(n − ∑ᵢkᵢ)` the simultaneous equations
hold exactly when `aᵢ = gᵢ − (kᵢ/n)(1 − T)` for every `i`; these values sum to `T`.
`Var T = (n/(n − ∑ᵢkᵢ))² ∑ᵢ Var gᵢ`; with a common level `K`, `T = n/(n − mK)·∑ᵢgᵢ − mK/(n − mK)`
and `reportedGenomeVariance n m K = (n/(n − mK))²·2mK/(n − K)²`. With matching retained eigenpairs
at every locus, each statistic has expectation `kᵢ(1 − H)/n + Sᵢ` and variance
`2kᵢ(1 − H)²/n² + 4(1 − H)Sᵢ/n`, where `H` is the total and `Sᵢ` the retained signal; its
known-total correction has expectation `Sᵢ`; and at zero signal the genome-wide estimate has
variance `2∑ kᵢ/(n − ∑ kᵢ)²`. All subtractions in denominators take place in `ℝ`.

That expression is the approximation of Equation (13); it is not asserted to be an exact variance.
For `mk < n`, the source's recommendation `n/(n − mk) < 2` holds if and only if `2mk < n`. For a
deterministic known total, correction leaves variance unchanged. For a random total `R` with finite
second moment, `Var[gᵢ − (kᵢ/n)(1 − R)] = Var gᵢ + (kᵢ/n)² Var R + 2(kᵢ/n) Cov(gᵢ, R)`, which is the
source's additive form when `Cov(gᵢ, R) = 0`. Finally, the `2 × 2` correlation matrices with
off-diagonal entries `1/2` and `1/4` share a unit eigenvector, with eigenvalues `3/2` and `5/4`,
whose ratio `6/5` is not one.

## Sources

- H. Shi, G. Kichaev and B. Pasaniuc, "Contrasting the genetic architecture of 30 complex traits from summary association data", American Journal of Human Genetics 99 (2016), 139–153, https://doi.org/10.1016/j.ajhg.2016.05.013 (PMC5005444). For the truncated form and local estimator, see Equations 7–8; for independent loci and common truncation, see Equations 9–13; for a supplied total, see Equations 14–15. Equation 7 does not state the matching-eigenpair hypotheses used here. Equation 15 omits the covariance term for a random total. The approximate-eigenpair bounds, the general per-direction expectation, the exact non-null variances and the 2 × 2 example are not in the source.
