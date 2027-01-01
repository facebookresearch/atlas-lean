# Conjugate reversal preserves individual root multiplicities

Let $P(z)=\sum_{k=0}^n a_kz^k$ be a self-inversive complex polynomial of degree $n\ge 1$,
with $a_{n-k}=\omega\overline{a_k}$ for all $k$ and $|\omega|=1$. If
$\zeta_1,\ldots,\zeta_n$ are its roots listed with multiplicity, then

$$
P(z)=\omega\overline{a_n}\prod_{j=1}^n(1-\overline{\zeta_j}z).
$$

None of the roots is zero. For every $\zeta\ne 0$, the multiplicity of $\zeta$ as a root of
$P$ equals that of $1/\overline\zeta$. Thus reflection matches individual roots inside and
outside the unit circle with all their repetitions, and fixes each root on the circle.

## Depends on

- [Self-inversive polynomials](self-inversive.md)
- [Root multiplicity of a polynomial](../../subspace-polynomials-over-finite-fields/root-multiplicity.md)
- [Modulus of a complex number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md)

## Proof depends on

- [Self-inversive polynomials](self-inversive.md), for conjugate reversal and the nonzero constant coefficient.
- [The fundamental theorem of algebra](../../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), for factorization over $\mathbb C$.
- [Root multiplicities sum to the degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)

## Related results

- [The symmetry across the unit circle](reciprocal-pairs.md) gives the corresponding equality of the total inside and outside counts.

## Sources

[Conventions for the reflected derivative](README.md#conventions-for-the-reflected-derivative). The factorization and multiplicity statement are derived here.
