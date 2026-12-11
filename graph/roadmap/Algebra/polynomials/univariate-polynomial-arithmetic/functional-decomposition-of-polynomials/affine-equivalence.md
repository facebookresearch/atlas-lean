# Equivalence of decompositions by intermediate affine changes

Fix a coefficient field $K$ and a polynomial $f\in K[X]$ of degree greater than one. Consider decompositions $f=a_1\circ\cdots\circ a_r=b_1\circ\cdots\circ b_s$ with every factor of degree greater than one, not necessarily indecomposable. The two lists are **equivalent over $K$** if $r=s$ and there are degree-one polynomials $L_0,\ldots,L_r\in K[X]$ with $L_0=L_r=X$ such that

$$b_i=L_{i-1}\circ a_i\circ L_i^{-1}\qquad (1\le i\le r).$$

Here $L_i^{-1}$ means the inverse for composition, not a reciprocal in the rational function field.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../polynomial-ring.md)
- [Substitution of one univariate polynomial into another](composition.md)
- [Natural degree is multiplicative under polynomial composition](degree.md)

## Proof depends on

None; this is a definition.

## Expansion

The remaining prerequisite is the compositional inverse of an affine polynomial with nonzero slope.

## Sources

- Michael E. Zieve and Peter Müller, [*On Ritt’s polynomial decomposition theorems*](https://arxiv.org/pdf/0807.3578v1), arXiv:0807.3578v1, §2.1, pp. 6–7, definition preceding Corollary 2.3; §5.2, p. 31, for equivalence after extension of the coefficient field.
- Mark Giesbrecht, [*Some Results on the Functional Decomposition of Polynomials*](https://arxiv.org/pdf/1004.5433v1), arXiv:1004.5433v1, §1.1, p. 12, for affine normalization of polynomial decompositions over arbitrary fields.
