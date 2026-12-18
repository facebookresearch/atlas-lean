# Four orthogonal classes of three-square representations

Let $f_i\in\mathbb R[x,y]$ be homogeneous of degree $i$ for $i=2,3,4$, and set

$$
f=f_2 z^2+f_3 z+f_4.
$$

Assume $f(x,y,z)\ge 0$ for all real $x,y,z$; the point $(0:0:1)$ is a real projective zero in these coordinates. Require the following in $\mathbb R[x,y]$: the binary sextic $D=4f_2f_4-f_3^2$ has no nonconstant square divisor, $f_3$ is not a multiple of $f_2$, and $f_2$ is not the square of a linear form.

Consider the triples $p=(p_1,p_2,p_3)^{\mathsf T}$ of homogeneous quadratic polynomials in $\mathbb R[x,y,z]$ satisfying the polynomial identity

$$
f=p_1^2+p_2^2+p_3^2.
$$

Identify two triples $p,p'$ if $p'=Sp$ for a constant real $3\times3$ matrix $S$ with $S^{\mathsf T}S=I_3$. Then there are **exactly four equivalence classes**. The matrix acts on the three summands, not on the variables of $f$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) gives the polynomial ring in $z$ with coefficient ring $\mathbb R[x,y]$; homogeneity specifies the total degree of every monomial with nonzero coefficient.
- [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md) explains why the zero represented by $(0,0,1)$ is independent of the chosen homogeneous coordinates up to scaling.
- [Finite sums of squares](../../../rings-and-fields/sums-of-squares-and-orderable-fields/sum-of-squares.md) is used here for three polynomial summands, each of degree two before squaring.
- [The orthogonal group is compact](../../../../GroupTheory/linear-groups/orthogonal-and-unitary-groups/is-compact-orthogonal-group.md) specifies the real matrix group used here, and [Orbit of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/orbit.md) gives the equivalence classes for its action on the columns $p$.
- The polynomial predicate `Squarefree` applies to the binary sextic $4f_2f_4-f_3^2$, not to the ternary quartic itself.

## Proof depends on


- The binary quadratic $f_2$ is positive definite in this case: §2 uses the fact that a nonnegative binary quadratic that is not a square has rank two, as seen by [Diagonalization of quadratic forms](../../../../LinearAlgebra/bilinear-and-quadratic-forms/diagonalization-of-quadratic-forms.md).
- Proposition 1.1(b) in its homogeneous form, Corollary 1.2, counts pairs of binary forms $\xi,\eta$ of degrees two and three solving $\eta^2+f_2\xi^2=4f_2f_4-f_3^2$.
- Sections 2.3 and 2.6 pass between the binary equation and quadratic triples, with $\xi^2,\eta^2$ independent of the orthogonal normalization.
- Sections 2.7–2.8 show that the sixteen signed solutions give four pairs $(\xi^2,\eta^2)$ under the stated hypotheses and that representations giving the same pair are orthogonally equivalent.
- [Four signed solutions per squared binary pair](binary-sextic-sign-fibers.md)
- [The squared binary invariant of a quartic representation](quartic-squared-invariants.md)
- [Realization of binary solutions by quartic representations](realize-quartic-squared-invariants.md)
- [Equal squared invariants imply orthogonal equivalence](quartic-invariants-determine-orbit.md)

## Expansion

Establish the sixteen-solution count for $\eta^2+f_2\xi^2=D$ using Pfister–Scheiderer, Proposition 1.1(b) and its homogeneous form, Corollary 1.2. Expand the norm count via prime factorization in the integral closure of $\mathbb R[t]$ in $\mathbb R(t)(\sqrt{-q})$, where $q(t)=f_2(t,1)$. Verify that $D$ is nonnegative and square-free, that $f_2$ does not divide $D$ because $f_2$ is irreducible and does not divide $f_3$, and that setting $y=1$ preserves the degree and the hypotheses needed for the count. Use the four-element sign fibers to obtain four squared pairs, then combine normalization, realization, and orthogonal equivalence to identify those pairs with the orbits under the full real orthogonal group acting on the three summands.

## Sources

- Albrecht Pfister and Claus Scheiderer, [*An elementary proof of Hilbert's theorem on ternary quartics*](https://doi.org/10.1016/j.jalgebra.2012.07.042), *Journal of Algebra* **371** (2012), 1–25. Locators for [arXiv:1009.3144v1](https://arxiv.org/abs/1009.3144v1): Hilbert's existence theorem as recalled in the introduction, p. 1; the real-zero normal form (2.1), p. 6; orthogonal equivalence, Definition 2.5, pp. 7–8; §§2.6–2.8 and the count in Proposition 2.9(b), pp. 8–9; Theorem 9.5(a), p. 25.
- Mathlib, [MvPolynomial.IsHomogeneous](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Homogeneous.lean#L46 "MvPolynomial.IsHomogeneous") and [Squarefree](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Squarefree/Basic.lean#L42 "Squarefree"), for the polynomial conventions.
