# Division polynomials of a Weierstrass curve

Let $W$ be a Weierstrass curve $Y^2+a_1XY+a_3Y=X^3+a_2X^2+a_4X+a_6$ over a commutative ring $R$, with

$$b_2=a_1^2+4a_2,\quad b_4=2a_4+a_1a_3,\quad b_6=a_3^2+4a_6,\quad b_8=a_1^2a_6+4a_2a_6-a_1a_3a_4+a_2a_3^2-a_4^2 .$$

Put $\psi_2=2Y+a_1X+a_3$ in the bivariate polynomial ring $R[X][Y]$, and let

$$\Psi_3=3X^4+b_2X^3+3b_4X^2+3b_6X+b_8,$$

$$\Psi_4^{\mathrm{pre}}=2X^6+b_2X^5+5b_4X^4+10b_6X^3+10b_8X^2+(b_2b_8-b_4b_6)X+(b_4b_8-b_6^2),$$

viewed as constants in $R[X][Y]$. For elements $B,c,d$ of a commutative ring define $P:\mathbb N\to$ that ring by $P(0)=0$, $P(1)=1$, $P(2)=1$, $P(3)=c$, $P(4)=d$ and, for $n\ge0$ with $m=\lfloor n/2\rfloor$,

$$P(n+5)=\begin{cases}P(m+4)\,P(m+2)^3\,\beta_m-P(m+1)\,P(m+3)^3\,\beta_{m+1}, & n \text{ even},\\ P(m+2)^2\,P(m+3)\,P(m+5)-P(m+1)\,P(m+3)\,P(m+4)^2, & n \text{ odd},\end{cases}$$

where $\beta_m=B$ for even $m$ and $\beta_m=1$ for odd $m$. For an integer $n$, the $n$-th bivariate division polynomial of $W$ is

$$\psi_n=\operatorname{sign}(n)\,P(|n|)\cdot\begin{cases}\psi_2, & n\text{ even},\\ 1, & n\text{ odd},\end{cases}$$

with $P$ formed from $B=\psi_2^4$, $c=\Psi_3$ and $d=\Psi_4^{\mathrm{pre}}$. Thus $\psi_0=0$, $\psi_1=1$, $\psi_3=\Psi_3$, $\psi_4=\Psi_4^{\mathrm{pre}}\psi_2$ and $\psi_{-n}=-\psi_n$, and $\psi_2$ is the polynomial above.

## Sources

- Mathlib, [`WeierstrassCurve.ψ`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/EllipticCurve/DivisionPolynomial/Basic.lean#L401 "WeierstrassCurve.ψ"), defined through [`normEDS`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/EllipticDivisibilitySequence.lean#L635 "normEDS") and [`preNormEDS'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/EllipticDivisibilitySequence.lean#L470 "preNormEDS'").
