# Counting distinct boundary roots by derivative multiplicity

Let $P$ be a complex polynomial of degree $n\ge1$, and let $R>0$. Write $m_z(P)$ for the multiplicity at $z$, taken to be zero at a nonroot. Let $I_R$ and $O_R$ count roots of $P$ with multiplicity in $|z|<R$ and $|z|>R$, respectively. Let $S_R$ be the set of distinct roots of $P$ with $|z|=R$. Then

$$
I_R+O_R+|S_R|+\sum_{z\in S_R}m_z(P')=n.
$$

Thus $|S_R|=n-I_R-O_R$ if and only if every root on the circle is simple. Zeros of the derivative on the circle that are not roots of $P$ contribute nothing to the sum.

## Depends on

- [Root multiplicity of a polynomial](../../subspace-polynomials-over-finite-fields/root-multiplicity.md).
- [Polynomials in one variable](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md).
- The formal derivative $P'$ sends a term $a_jz^j$ of positive degree to $ja_jz^{j-1}$ and sends constants to zero.

## Proof depends on

- [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)
- [Root multiplicity after formal differentiation](../../taylor-expansion-and-double-roots/root-multiplicity-after-formal-differentiation.md).
- Every nonconstant complex polynomial splits into linear factors, so its set of distinct roots is finite.
- A finite sum of nonnegative integers is zero exactly when every summand is zero.

## Expansion

Check which counts in the unit-circle application include multiplicities. Partition the distinct roots by comparing their moduli with $R$. On the circle separate one copy of each root before applying the differentiation formula to its remaining multiplicity.

## Sources

- R. S. Vieira, *On the number of roots of self-inversive polynomials on the complex unit circle*, arXiv:1504.00615v2, for the unit-circle application. The identity for arbitrary radii follows by summing root multiplicities.
