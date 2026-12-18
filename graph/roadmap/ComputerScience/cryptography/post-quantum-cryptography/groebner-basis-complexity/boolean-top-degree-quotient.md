# Boolean Top Degree Quotient

The quotient ring
$B = \mathbb{F}_2[x_0, \dots, x_{n-1}] / \langle x_0^2, \dots, x_{n-1}^2 \rangle$, namely
`MvPolynomial (Fin n) (ZMod 2) ⧸ (booleanTopDegreeIdeal n).toIdeal`, the ring $B$ of
Bardet–Faugère–Salvy–Spaenlehauer. Its variables square to zero, which differs from Mathlib's
`BooleanRing` condition $x^2 = x$. Its degree-$e$ piece is
`quotientPiece (booleanTopDegreeIdeal n) e`.
