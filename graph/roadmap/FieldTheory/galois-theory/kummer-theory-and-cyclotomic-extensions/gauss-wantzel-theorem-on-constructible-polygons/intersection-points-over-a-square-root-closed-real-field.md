# Intersection points over a square-root-closed real field

Let $K\subseteq\mathbb R$ be a subfield containing the nonnegative square root of each of its nonnegative elements. Consider lines through two distinct points of $K^2$ and circles centred at a point of $K^2$ through a different point of $K^2$. Every point of the intersection of two such lines, when that intersection is finite, of such a line and such a circle, or of two such circles, when that intersection is finite, has both coordinates in $K$.

## Depends on

- [Subfield](../../../../Algebra/rings-and-fields/subfield.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Quadratic formula over a field](../../../../Analysis/complex-analysis/geometric-function-theory/injective-holomorphic-maps/joukowsky-map-and-the-slit-plane/quadratic-formula-over-a-field.md): the roots of a quadratic whose discriminant has a square root in the field.
- A line through $(p_1,p_2)\ne(q_1,q_2)$ is the zero set of $(q_2-p_2)(x-p_1)-(q_1-p_1)(y-p_2)$, and a circle centred at $c$ through $d$ is the zero set of $(x-c_1)^2+(y-c_2)^2-(d_1-c_1)^2-(d_2-c_2)^2$ (plain text).
- [Coordinates of the Cramer map](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/cramer-s-replacement-column-formula/coordinates-of-the-cramer-map.md): the Cramer vector has determinant coordinates.
- For a square matrix $A$ and a column $b$, $A$ times the Cramer vector of $b$ is $\det A\cdot b$ (Mathlib, `Matrix.mulVec_cramer`).
- A real quadratic with a real root has nonnegative discriminant (plain text).

## Expansion

- Formalize the coordinates of intersection points over a square-root-closed real field.

## Sources

- The result is derived here.
