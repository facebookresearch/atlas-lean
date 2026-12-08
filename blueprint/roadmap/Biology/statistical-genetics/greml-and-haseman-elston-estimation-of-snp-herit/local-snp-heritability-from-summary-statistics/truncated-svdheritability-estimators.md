# Truncated SVDHeritability estimators

Truncated-SVD local heritability and its coupled multi-locus corrections under Gaussian
summary-effect models. Here `h` denotes the source's `h²`. The reference eigenbasis is complete,
orthonormal and ordered by decreasing eigenvalue; only its first `k < rank` directions are used.
Matching population eigenvectors gives the exact per-direction expectation. Matching their
eigenvalues gives the usual noise correction; unbiasedness additionally requires full retained
signal. At zero signal, eigenvector matching alone leaves the eigenvalue ratio in the noise term;
with matching eigenvalues the uncorrected statistic then has variance `2k/n²` and the corrected
estimator `2k/(n − k)²`.

Approximate eigenpairs are treated by bounds on the projected covariance and mean residuals,
with nonnegative tolerances `δ` and `η`. These give an expectation error bound, rather than an
unconditional equality. Finite second moments and independence are explicit for the genotype
variables, residual and summary-effect vectors. The phenotype is the sum of actual locus effects
and the residual, with unit variance. Unequal truncations have a unique simultaneous solution
when the individual and total denominators are nonzero. The genome-wide estimate has variance `(n/(n
− ∑ kᵢ))²` times the sum of the statistics' variances, and common truncation gives its displayed
closed form. With matching retained eigenpairs at every locus, each statistic has expectation `kᵢ(1
− H)/n + Sᵢ` and variance `2kᵢ(1 − H)²/n² + 4(1 − H)Sᵢ/n`, where `H` is the total and `Sᵢ` the
retained signal; its known-total correction has expectation `Sᵢ`; and at zero signal the genome-wide
estimate has variance `2∑ kᵢ/(n − ∑ kᵢ)²`. All subtractions in denominators take place in `ℝ`.

`reportedGenomeVariance` records the approximate expression of Equation (14), without asserting
that it is an exact Gaussian variance or imposing an unspecified approximation tolerance.
The recommendation that the inflation factor be less than two is recorded as its equivalent
sample-size condition.
For a deterministic known total, correction leaves variance unchanged. For a random total, the
covariance term is explicit; zero covariance is required for the source's additive expression.
Finally, the `2 × 2` correlation matrices with off-diagonal entries `1/2` and `1/4` share a unit
eigenvector, with eigenvalues `3/2` and `5/4`, whose ratio `6/5` is not one.

## Sources

- H. Shi, G. Kichaev and B. Pasaniuc, "Contrasting the genetic architecture of 30 complex traits from summary association data", American Journal of Human Genetics 99 (2016), 139–153, Material and Methods, Equations (7)–(15), https://doi.org/10.1016/j.ajhg.2016.05.013.
