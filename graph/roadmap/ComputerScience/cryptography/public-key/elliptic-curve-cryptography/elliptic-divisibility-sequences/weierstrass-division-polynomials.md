# Division polynomials of a Weierstrass equation

Let $R$ be a commutative ring and fix a Weierstrass equation

$$
Y^2+a_1XY+a_3Y=X^3+a_2X^2+a_4X+a_6
$$

with coefficients in $R$. Its division polynomials $\psi_n\in R[X,Y]$, indexed by $n\in\mathbb Z$, are the following normalized sequence. The construction does not require the equation to be nonsingular or $2$ to be invertible in $R$.

Write $b_2=a_1^2+4a_2$, $b_4=2a_4+a_1a_3$, $b_6=a_3^2+4a_6$, and $b_8=a_1^2a_6+4a_2a_6-a_1a_3a_4+a_2a_3^2-a_4^2$. Put

$$
\begin{aligned}
B &= 2Y+a_1X+a_3,\\
C &= 3X^4+b_2X^3+3b_4X^2+3b_6X+b_8,\\
D &= 2X^6+b_2X^5+5b_4X^4+10b_6X^3+10b_8X^2\\
  &\qquad +(b_2b_8-b_4b_6)X+b_4b_8-b_6^2.
\end{aligned}
$$

Define $h_0=0$, $h_1=h_2=1$, $h_3=C$, $h_4=D$. Write $e_m=B^4$ for even $m$ and $e_m=1$ for odd $m$. The remaining positive indices are defined by

$$
\begin{aligned}
h_{2m} &= h_{m-1}^2h_mh_{m+2}-h_{m-2}h_mh_{m+1}^2 &&(m\ge 3),\\
h_{2m+1} &= e_m h_{m+2}h_m^3-e_{m+1}h_{m-1}h_{m+1}^3 &&(m\ge 2).
\end{aligned}
$$

Extend by $h_{-m}=-h_m$. Then $\psi_n=Bh_n$ for even $n$ and $\psi_n=h_n$ for odd $n$. In particular, the first five terms are $0,1,B,C,BD$; no step divides by $B$.

## Sources

- Mathlib, [division polynomials of Weierstrass curves](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/EllipticCurve/DivisionPolynomial/Basic.lean#L396-L428) and [the recurrence for a normalized elliptic divisibility sequence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/EllipticDivisibilitySequence.lean#L468-L483), extended to integer indices there by `preNormEDS` and `normEDS`.
