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

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md)
- [Finite sums of squares](../../../rings-and-fields/sums-of-squares-and-orderable-fields/sum-of-squares.md)
- [The orthogonal group is compact](../../../../GroupTheory/linear-groups/orthogonal-and-unitary-groups/is-compact-orthogonal-group.md)
- [Orbit of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/orbit.md)
- [Squarefree elements](../../../divisibility-and-gcd/squarefree-elements/statement.md)

## Proof depends on

- [The discriminant of an everywhere nonnegative quadratic is nonpositive](../../../polynomials/the-discriminant-and-roots-of-a-quadratic/nonpositive-discriminant-of-a-nonnegative-quadratic.md)
- [Diagonalization of quadratic forms](../../../../LinearAlgebra/bilinear-and-quadratic-forms/diagonalization-of-quadratic-forms.md)
- [Four signed solutions per squared binary pair](binary-sextic-sign-fibers.md)
- [The squared binary invariant of a quartic representation](quartic-squared-invariants.md)
- [Realization of binary solutions by quartic representations](realize-quartic-squared-invariants.md)
- [Equal squared invariants imply orthogonal equivalence](quartic-invariants-determine-orbit.md)

## Expansion

- Positive definiteness and irreducibility of $f_2$ under the quartic hypotheses.
- The sign and divisibility conditions $D\ge 0$ on $\mathbb R^2$ and $f_2\nmid D$ in $\mathbb R[x,y]$.
- Preservation of degrees, squarefreeness of the sextic and nondivisibility by the quadratic under $y=1$.
- The count of sixteen ordered pairs of real binary forms $(\xi,\eta)$ of degrees two and three satisfying $\eta^2+f_2\xi^2=D$.

## Sources

- Albrecht Pfister and Claus Scheiderer, *An elementary proof of Hilbert's theorem on ternary quartics*, Journal of Algebra 371 (2012), 1–25, doi:10.1016/j.jalgebra.2012.07.042; arXiv:1009.3144v1, introduction, p. 1; (2.1), p. 6; Definition 2.5, pp. 7–8; §§2.6–2.8 and Proposition 2.9(b), pp. 8–9; Theorem 9.5(a), p. 25 (not read; unverified).
- Mathlib, [MvPolynomial.IsHomogeneous](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Homogeneous.lean#L46 "MvPolynomial.IsHomogeneous") and [Squarefree](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Squarefree/Basic.lean#L42 "Squarefree"), for the polynomial conventions.
