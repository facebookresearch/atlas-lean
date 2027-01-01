# Rank and signature count roots with a nonvanishing weight

Let $R$ be a real closed field, ordered so that its nonnegative elements are exactly its squares, set $C=R(\mathrm i)$ with $\mathrm i^2=-1$, and take $f,g\in R[X]$ with $f$ monic. For the Hermite form $H(f,g)$, its rank is

$$\operatorname{rk} H(f,g)=\#\{z\in C:f(z)=0,\ g(z)\ne0\}.$$

Its signature is

$$\operatorname{sg} H(f,g)=\#\{x\in R:f(x)=0,\ g(x)>0\}-\#\{x\in R:f(x)=0,\ g(x)<0\}.$$

Both counts are of **distinct** roots. Rank counts roots in $C$, whereas the signed difference uses only roots in $R$. Here rank is the number of nonzero diagonal squares after diagonalization by congruence, and signature is the number of positive squares minus the number of negative ones.

## Depends on

- [The Hermite form of a monic polynomial with a weight](weighted-form.md)
- [Real closed field](../../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/squares-and-powers-in-real-closed-fields/real-closed-field.md)
- [In an ordered real closed field the nonnegative elements are the squares](../../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/squares-and-powers-in-real-closed-fields/nonnegative-squares.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)

## Proof depends on

- [Real roots and conjugate pairs in the Hermite form](real-and-conjugate-blocks.md)

The rank and the difference of the two signs are invariant under congruence over the ordered coefficient field, as in Reminder 1.6.1(h).

## Expansion

Sum the real and conjugate-pair contributions to the rank and signature in Schweighofer, Theorem 1.6.5, pp. 26–27.

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), lecture notes, arXiv:2205.04211v1, §1.6, Theorem 1.6.5, printed p. 26, proof p. 27; rank and signature convention in Reminder 1.6.1(h), p. 24.
