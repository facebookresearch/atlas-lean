# Covering numbers and Dudley entropy integral

For a class $F$ of real functions on a set $Z$ and a sample
$S=(z_1,\ldots,z_m)\in Z^m$ with $m\ge 1$, let $A$ be the set of vectors
$(f(z_1),\ldots,f(z_m))$ for $f\in F$. Suppose $A$ is nonempty and bounded.
Write $R(A)$ for its empirical Rademacher complexity, with independent uniform signs, no absolute value
and a factor $1/m$. For $\varepsilon>0$, write $N(A,\varepsilon)$ for the least number of
closed balls of radius $\varepsilon$ centred in $A$ that cover $A$ in the
empirical distance

$$
d(a,b)=\left(\frac1m\sum_{i=1}^m(a_i-b_i)^2\right)^{1/2}.
$$

See [Sqrt mul empirical L2 Dist](sqrt-mul-empirical-l2-dist.md) for the conversion to Euclidean radii.
The chaining bounds use several scales:

- [Dudley discrete](dudley-discrete.md)
- [Dudley comparison](dudley-comparison.md)
- [Dudley integral](dudley-integral.md), with $0\in A\subseteq[-1,1]^m$ and integration over $(\alpha,1/2]$ for $\alpha>0$.

## Expansion

Prove the single-scale bound for every $\varepsilon>0$, with
$D=\sup_{a,b\in A}d(a,b)$ the empirical diameter and $\ln$ the natural logarithm:

$$
R(A)\le \varepsilon+D\sqrt{\frac{2\ln N(A,\varepsilon)}{m}}.
$$

## Depends on

- [Sample Values](sample-values.md)
- [Empirical L2 Dist](empirical-l2-dist.md)
- [Empirical Covering Number](empirical-covering-number.md)
- [Empirical Rademacher complexity](rademacher-complexity.md)

## Proof depends on

- [Translation invariance](rademacher-complexity-add-singleton.md)
- [Single-scale bound, general covering-number form](rademacher-complexity-le-add-mul-sqrt-lo.md)
- [Massart's finite-class lemma](rademacher-complexity-le-of-finite.md)

## Sources

- M. Telgarsky, *Deep learning theory lecture notes*, version 2021-10-27 v0.0-e7150f2d (alpha), [Definition 13.1](https://mjt.cs.illinois.edu/dlt/#definition:13.1), [Definition 15.1](https://mjt.cs.illinois.edu/dlt/#definition:15.1), [Theorem 15.1](https://mjt.cs.illinois.edu/dlt/#theorem:15.1) and [Theorem 15.2](https://mjt.cs.illinois.edu/dlt/#theorem:15.2). Theorem 15.1 uses the supremum of the Euclidean norms, not the diameter. Theorem 15.2 uses unnormalized complexity and Euclidean radii.
- `CSLibExt/MachineLearning/CoveringRademacher.lean`, `sampleValues`, `empiricalL2Dist`, `empiricalCoveringNumber` and `sqrt_mul_empiricalL2Dist`; `CSLibExt/MachineLearning/DudleyRademacher.lean`, `dudley_discrete`, `dudley_comparison`, `dudleyIntegralRHS` and `dudley_integral` for the normalized conventions and bounds.
