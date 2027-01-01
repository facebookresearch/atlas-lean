# A directional derivative along a nonzero vector maps real binary forms of degree $l\ge1$ onto those of degree $l-1$, with kernel spanned by the $l$-th power of the orthogonal linear form

For $l\ge0$ let $H_l$ be the real vector space of homogeneous polynomials of degree $l$ in $x=(x_1,x_2)$, of dimension $l+1$. Fix a nonzero $v\in\mathbb R^2$, let $v^\perp=(-v_2,v_1)$, and write $\partial_v=v_1\partial_{x_1}+v_2\partial_{x_2}$.

**Lemma.** For $l\ge1$, $\partial_v$ maps $H_l$ linearly onto $H_{l-1}$, and its kernel in $H_l$ is the line spanned by $(v^\perp\cdot x)^l$. On $H_0$, $\partial_v$ is zero.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md), with real coefficients in two variables; $H_l$ consists of the homogeneous ones of degree $l$ together with $0$.

## Proof depends on

- [Iterated partial derivatives of a homogeneous polynomial](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/partial-derivatives-of-homogeneous-polynomials/iterate-pderiv.md), for the lowering of degree by a coordinate partial derivative.
- An invertible linear change of variables maps $H_l$ onto itself for every $l$ (plain text).
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md), for the dimension of the kernel.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
