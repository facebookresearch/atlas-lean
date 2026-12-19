# Conjugacy of strictly triangular automorphisms of the polynomial plane

Let $k$ be a field of characteristic zero. Let $G$ be the group, under composition, of polynomial automorphisms of the form

$$
(x,y)\longmapsto (x+f(y),\,y+c),\qquad f\in k[y],\quad c\in k.
$$

Conjugacy is taken **inside $G$**: two maps $F,F'$ are conjugate here if $F'=H F H^{-1}$ for some $H\in G$.

Each conjugacy class has exactly one representative in the following list:

1. $(x,\,y+\lambda)$ for $\lambda\in k$, including the identity at $\lambda=0$.
2. $(x+g(y),\,y)$ for $0\ne g\in k[y]$. If $n=\deg g\ge1$, the coefficient of $y^{n-1}$ in $g$ must be zero. Nonzero constant polynomials $g$ are included without a coefficient condition.

The second family has no monicity requirement. Distinct listed representatives are not identified by conjugation in this group.

## Depends on

- [Field](../../rings-and-fields/field.md) and [Undergraduate ring theory: a reading guide](../../../RingTheory/commutative-rings/undergraduate-ring-theory-reading-guide.md), §1, for the coefficient field and its characteristic.
- [Polynomials in one variable over a semiring](../univariate-polynomial-arithmetic/polynomial-ring.md), for the polynomial in the second coordinate variable and its coefficients.
- [Composition of regular functions](../polynomial-maps-between-affine-spaces/comp.md), for composition by substitution of the coordinate polynomials. Maubach, §1.2 (v1, p. 3), specifies the strictly triangular subgroup used here.

## Proof depends on

- Maubach, Example 1.2 (v1, p. 3): every strictly triangular polynomial automorphism is unipotent, so Lemma 2.2 applies to the maps in this group.
- Maubach, Lemmas 2.2 and 2.6 and Theorem 2.7(2) (v1, pp. 4–5): the exponential description, the elementary conjugation formula and the image identity for the associated locally nilpotent derivation are used in the proof on p. 7.
- Proposition 2.9 (v1, p. 6) gives the pure translation representative when the translation in the last coordinate is by a unit; Theorem 2.11 handles the remaining case and uniqueness (p. 7).
- [Conjugation by a first-coordinate shear in the polynomial plane](first-coordinate-shear-conjugation.md)
- [Image of the polynomial finite difference under translation](polynomial-translation-finite-difference-image.md)
- [The next-to-leading coefficient under polynomial translation](next-to-leading-coefficient-under-translation.md)

## Expansion


Use the shear conjugation formula and the finite-difference image to eliminate the first-coordinate polynomial when the second-coordinate increment is nonzero. When the increment is zero, use the coefficient translation formula to center a nonconstant polynomial. Complete the classification by proving invariance of the second-coordinate increment, checking uniqueness under arbitrary strictly triangular conjugators, and treating constants and the identity separately.

## Sources

- Stefan Maubach, [*Invariants and conjugacy classes of triangular polynomial maps*](https://doi.org/10.1016/j.jpaa.2015.05.001), *Journal of Pure and Applied Algebra* **219** (2015), no. 12, 5206–5224. Locators for [arXiv:1307.6469v1](https://arxiv.org/pdf/1307.6469v1): §1.2, p. 3 (strictly triangular group); §2.2, Theorem 2.11, p. 7 (field case and proof).
