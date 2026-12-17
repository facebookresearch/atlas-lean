# Ridgeless random-features bias and variance coefficients

For $\zeta,\psi_1,\psi_2>0$, set $a=\psi_1$, $b=\psi_2$, $r=\zeta^2$, and $s=\min\{a,b\}$. Define

$$
c=-\frac{\sqrt{(sr-r-1)^2+4rs}+sr-r-1}{2r}.
$$

At these parameters, define $E_{j,\mathrm{rless}}(\zeta,\psi_1,\psi_2)=E_j$ for $j=0,1,2$ by

$$
\begin{aligned}
E_0={}&-c^5r^3+3c^4r^2+(ab-b-a+1)c^3r^3-2c^3r^2-3c^3r\\
&+(a+b-3ab+1)c^2r^2+2c^2r+c^2+3abcr-ab,\\
E_1={}&bc^3r^2-bc^2r+abcr-ab,\\
E_2={}&c^5r^3-3c^4r^2+(a-1)c^3r^3+2c^3r^2+3c^3r\\
&-(a+1)c^2r^2-2c^2r-c^2.
\end{aligned}
$$

On the domain $E_0\ne0$, the pair of ridgeless risk coefficients is $(B_{\mathrm{rless}},V_{\mathrm{rless}})=(E_1/E_0,E_2/E_0)$, with bias first and variance second.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Mei and A. Montanari, The generalization error of random features regression: precise asymptotics and the double descent curve, Communications on Pure and Applied Mathematics 75(4) (2022), 667–766, doi:10.1002/cpa.22008, arXiv:1908.05355v5, Section 5.2.1, Theorem 3, Eqs. (24)–(27).
