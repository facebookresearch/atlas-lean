# Small-noise stochastic growth and the variance penalty

For a nonempty finite
age-structured population and a probability measure `μ`, let `A` be a random nonnegative Leslie
matrix with survival probabilities in `[0,1]`, and let its fixed mean `mean` be irreducible and
primitive, with positive Perron root `lam`, stable age vector `w`, and reproductive values `v`.
Entrywise finite second moments supply the measurability and integrability needed for covariance and
variance. Simplicity is stated explicitly to use Caswell's sensitivity prerequisite.

The covariance tensor is the expected Kronecker square of `A - mean`; its contraction is
the expected square of `vᵀ(A - mean)w`. Hence the defined small-noise approximation is
`log lam` minus a nonnegative correction. If only entry `(i,j)` varies, its correction is
`d² Var(Aᵢⱼ)/(2 lam²)`, where `d` is the entry derivative of the eigenvalue branch supplied
by Caswell's formula. Under `vᵀw = 1`, `d = vᵢwⱼ`. For nonzero sensitivity, the correction
vanishes exactly at zero variance, equivalently when that entry equals its mean almost
surely, and approximate fitness strictly decreases with variance at fixed mean.

Price and Jones apply this formula to serially independent environments with small fluctuations. The
recorded identities concern the one-step law and the defined approximation; they do not quantify how
close it is to exact fitness. Their source gives neither an error order nor a quantitative smallness
condition. The exact stochastic growth rate is the limit of normalized log population size; under
weak ergodicity it does not depend on the nonnegative nonzero initial vector (background, not stated
here). Exact fitness can depend on the whole distribution, so the variance ordering below is
asserted only for the approximation.

## Sources

- M. H. Price and J. H. Jones, "Fitness-maximizers employ pessimistic probability weighting for decisions under risk", Evolutionary Human Sciences 2 (2020), e28, §5, Eqs. (6)–(13), the sensitivity formula after Eq. (13), and Table 1, https://doi.org/10.1017/ehs.2020.28; S. D. Tuljapurkar, "Population dynamics in variable environments. III. Evolutionary dynamics of r-selection", Theoretical Population Biology 21 (1982), 141–165, https://doi.org/10.1016/0040-5809(82)90010-7.
