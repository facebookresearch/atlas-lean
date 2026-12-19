# Complete functional decomposition over a coefficient field

Let $K$ be a field, of any characteristic. A polynomial $u\in K[X]$ of degree greater than one is **indecomposable over $K$** if there are no $a,b\in K[X]$ of degrees greater than one with $u=a\circ b$. A **complete decomposition over $K$** of $f\in K[X]$, $\deg f>1$, is an ordered list $(u_1,\ldots,u_r)$ of such indecomposable polynomials with

$$f=u_1\circ\cdots\circ u_r.$$

The rightmost factor is substituted first. The coefficient field specifies where the factors are allowed to lie.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../polynomial-ring.md)
- [Substitution of one univariate polynomial into another](composition.md)
- [Natural degree is multiplicative under polynomial composition](degree.md)

## Proof depends on

None; this is a definition.

## Expansion


[Absolute indecomposability](absolute-indecomposability.md) tests for a decomposition over an algebraic closure rather than just over the coefficient field. For a monic polynomial, [normalization of a two-factor decomposition](monic-bidecomposition-normalization.md) makes both factors monic and the inner factor vanish at zero. In positive characteristic, [tame descent](tame-normal-bidecomposition-descent.md) puts both normalized factors in the coefficient field when the characteristic does not divide the outer degree. A local prerequisite remains: the description of the degree of a nonconstant polynomial by its highest nonzero coefficient.

## Sources

- Michael E. Zieve and Peter Müller, [*On Ritt’s polynomial decomposition theorems*](https://arxiv.org/pdf/0807.3578v1), arXiv:0807.3578v1, §1, pp. 1–2, for complex coefficients; §5.2, p. 31, for decompositions over the ground field versus an algebraic closure.
- Mark Giesbrecht, [*Some Results on the Functional Decomposition of Polynomials*](https://arxiv.org/pdf/1004.5433v1), arXiv:1004.5433v1, introduction, pp. 6–7, and §1.1, p. 12, for ground fields and extension fields.
