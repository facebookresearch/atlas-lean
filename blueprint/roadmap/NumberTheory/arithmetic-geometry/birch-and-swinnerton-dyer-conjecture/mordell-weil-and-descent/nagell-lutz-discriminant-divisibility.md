# Nagell–Lutz theorem

Every nonzero rational torsion point on an integral short Weierstrass elliptic curve $y^2 = x^3 + Ax + B$ has integer coordinates, and either $y = 0$ or $y^2$ divides $4A^3 + 27B^2$.

Let $A, B \in \mathbb{Z}$ satisfy $D = 4A^3 + 27B^2 \ne 0$, so that $E \colon y^2 = x^3 + Ax + B$ is an elliptic curve over $\mathbb{Q}$ with discriminant $\Delta = -16D \ne 0$. If $P = (x, y) \in E(\mathbb{Q}) \setminus \{O\}$ has finite order in the group $E(\mathbb{Q})$, then:

1. $x \in \mathbb{Z}$ and $y \in \mathbb{Z}$;
2. either $y = 0$ (equivalently, $2P = O$) or $y^2 \mid D$ (and in particular $y^2 \mid \Delta$).

## Proof sketch

Integrality of $x$ and $y$ for any nonzero torsion point is established by Nagell–Lutz integrality. Suppose $y \ne 0$; then $2P \ne O$ is also a nonzero rational torsion point, so $x(2P) \in \mathbb{Z}$ as well. By the duplication formula for $y^2 = x^3 + Ax + B$,

$$
x(2P) = \frac{(3x^2 + A)^2}{4y^2} - 2x = \frac{x^4 - 2Ax^2 - 8Bx + A^2}{4y^2}.
$$

Since $x, y, x(2P) \in \mathbb{Z}$, clearing denominators shows that $y^2$ divides $(3x^2 + A)^2$. Together with $y^2 = x^3 + Ax + B$, the polynomial identity

$$
(3x^2 + 4A)(3x^2 + A)^2 - 27(x^3 + Ax - B)(x^3 + Ax + B) = 4A^3 + 27B^2
$$

shows that $y^2$ divides $D = 4A^3 + 27B^2$.

## Depends on

- [Nagell–Lutz integrality](../../../diophantine-equations/higher-degree-equations/generalized-fruit-equation/short-weierstrass-torsion-integral.md), for the integral short Weierstrass curve and integrality clause
- [Mordell–Weil rank of an elliptic curve](../../mordell-weil-rank-of-an-elliptic-curve.md), for the group $E(\mathbb{Q})$ of rational points

## Proof depends on

- [Nagell–Lutz integrality](../../../diophantine-equations/higher-degree-equations/generalized-fruit-equation/short-weierstrass-torsion-integral.md), applied to both $P$ and $2P$ when $2P \ne O$
- [Torsion points whose order is a unit of a valuation subring are integral](../../../../AlgebraicGeometry/elliptic-curves/x-mem-valuation-subring-of-nsmul-eq-zero.md), for local valuation control of torsion coordinates

## Sources

- Joseph H. Silverman, [*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6), 2nd ed., GTM 106, Springer, 2009, Chapter VIII, §7, Theorem VIII.7.1 and Corollary VIII.7.2, pp. 239–241.
