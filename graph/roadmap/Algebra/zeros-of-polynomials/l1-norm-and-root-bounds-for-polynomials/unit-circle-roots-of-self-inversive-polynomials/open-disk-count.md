# Cohn’s disk count for the reflected derivative

Let $P(z)=\sum_{k=0}^n a_kz^k$ be a self-inversive complex polynomial of degree $n\ge 1$.
Form the reflected derivative

$$
Q(z)=\sum_{k=1}^n k\,\overline{a_k}\,z^{n-k}.
$$

For $z\ne 0$ this is $z^{n-1}\overline{P'(1/\overline z)}$. The number of zeros of $P$
in the **open** unit disk equals the number of zeros of $Q$ there, counting multiplicities.
Zeros on the boundary do not enter either count.

## Depends on

- [Self-inversive polynomials](self-inversive.md)
- [Polynomials in one variable](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Coefficients of the formal derivative](../../../polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/coefficients-of-the-formal-derivative/statement.md)
- [Root multiplicity of a polynomial](../../subspace-polynomials-over-finite-fields/root-multiplicity.md)
- [Open unit disc](../../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/unit-disk.md)
- [Modulus of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md)

## Proof depends on

- [The reflected derivative identity](reflected-derivative-identity.md), including the nonvanishing of $Q(0)$.
- [Positivity on circles just inside the unit circle](positive-real-part-near-the-circle.md)
- [A polynomial has at most as many roots as its degree](../../card-roots-le-degree.md), for finiteness of the two root lists.
- [Root multiplicities sum to the degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md), for the multiplicity count used in the positivity bound.
- [The order of a polynomial at a point is its root multiplicity](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/meromorphic-order-at-eval.md)
- [Rouché's theorem on a disc](../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md)

## Sources

[Conventions for the reflected derivative](README.md#conventions-for-the-reflected-derivative). The disk count is derived here.
