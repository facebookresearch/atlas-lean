# Generic nondegeneracy of smooth critical points

Fix $d \ge 1$, $\delta \ge 1$ and a direction $r \in (0, \infty)^d$, and identify a polynomial of degree at most $\delta$ in $z_1, \ldots, z_d$ with its coefficient vector in $\mathbb{C}^{m_\delta}$, where $m_\delta = \binom{\delta + d}{d}$. There is a proper algebraic subset $C \subsetneq \mathbb{C}^{m_\delta}$, that is, the common zero set of a collection of polynomials that is not all of $\mathbb{C}^{m_\delta}$, such that, for every square-free polynomial $H$ of degree $\delta$ whose coefficient vector is not in $C$, every [smooth critical point](../../smooth-multiple-and-cone-point-asymptotics/smooth-point-asymptotics/logarithmic-critical-equations.md) of $H$ in the direction $r$ is [nondegenerate](../../smooth-multiple-and-cone-point-asymptotics/smooth-point-asymptotics/nondegeneracy-of-a-smooth-critical-point.md).

## Depends on

- [Logarithmic equations for a smooth critical point](../../smooth-multiple-and-cone-point-asymptotics/smooth-point-asymptotics/logarithmic-critical-equations.md)
- [Nondegeneracy of a smooth critical point](../../smooth-multiple-and-cone-point-asymptotics/smooth-point-asymptotics/nondegeneracy-of-a-smooth-critical-point.md)

## Proof depends on

- [A genericity criterion by homogenization](../../../../../AlgebraicGeometry/varieties-and-projective-geometry/affine-varieties-and-polynomial-maps/generic-properties-of-polynomials/genericity-criterion-by-homogenization.md)
- [Explicit angular Hessian at a smooth critical point](explicit-hessian-at-a-smooth-critical-point.md)

## Proof outline

The source uses the form (5.25) of the explicit Hessian, with $V_i = w_i\partial_{z_i}H(w)/(w_d\partial_{z_d}H(w))$ and $U_{i,j}$ as in (5.24); at every smooth critical point $V_i = r_i/r_d$, so this agrees with the linked page's Hessian. After setting $w=z$ and multiplying every entry of this matrix by $z_d^3 (\partial_{z_d} H)^3$, one obtains a polynomial matrix whose determinant $D$ is a polynomial in $z$ and the coefficients of $H$. By the criterion it suffices to find, for each $\delta$, one polynomial of degree $\delta$ for which the homogenizations of $D = 0$ and the smooth critical point equations have no common zero in $\mathbb{P}^d$. The source takes $1 - z_1^\delta - \cdots - z_d^\delta$, for which $D$ is a constant times a monomial times $z_1^\delta + \cdots + z_d^\delta$, so already homogeneous; the critical point equations give $z_j^\delta = (r_j/r_1)\, z_1^\delta$, so $z_1^\delta + \cdots + z_d^\delta = (r_1 + \cdots + r_d)\, z_1^\delta / r_1$; since the $r_j$ are positive, the homogenized system has no solution.

## Sources

- Stephen Melczer, *An Invitation to Analytic Combinatorics: From One to Several Variables*, Texts & Monographs in Symbolic Computation, Springer, 2021; read in the author's submitted manuscript (2020), with that manuscript's numbering and page numbers: Definitions 5.4 and 5.7 and Lemma 5.5 with (5.24)–(5.25), pp. 203 and 211–212; §5.3.4, the part of the proof of Proposition 5.11 headed "Critical points are nondegenerate and finite in number", pp. 241–242. The source states this inside its proof of Proposition 5.11, for square-free $H$ and nonzero real directions; its argument applies when $r_1 + \cdots + r_d \ne 0$, and the statement here is the case of a positive direction. <https://melczer.ca/files/Melczer-SubmittedManuscript.pdf>
