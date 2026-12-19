# Unstable two-point Hurwitz differential on the Lambert curve

**Lemma (Eynard–Mulase–Safnuk, Remark 4.5, (4.9)).** On the branch of $w=ze^{-z}$ with $z=0$ at $w=0$, use $t=(1-z)^{-1}$ and write $w_i=w(t_i)$. The normalized genus-zero, two-part simple Hurwitz primitive is the series

$$\widehat H_{0,2}(t_1,t_2)=\sum_{a,b\geq 1}\frac{a^a b^b}{(a+b)a!b!}\,w_1^a w_2^b.$$

Its differential taken once in each variable is

$$d_1d_2\widehat H_{0,2}=\frac{dt_1\otimes dt_2}{(t_1-t_2)^2}-\frac{dw_1\otimes dw_2}{(w_1-w_2)^2},$$

where $d_i$ differentiates in variable $i$ and the differential factors are tensored, not wedged. Thus the Hurwitz differential differs from the fundamental bidifferential in the $t$ coordinate by the pullback of the Cauchy bidifferential in the $w$ coordinate.

**Proof.** Proposition 3.6, (3.9), gives the primitive as $\log((z_1-z_2)/(w_1-w_2))-z_1-z_2$, with $z_i=1-1/t_i$ and the logarithm taken near $w_1=w_2=0$ with value zero there. The mixed differential kills the separate one-variable terms. Since $z_1-z_2=(t_1-t_2)/(t_1t_2)$, differentiating the logarithm gives the stated difference, computed off the diagonals and interpreted near the origin by the series.

## Depends on

- [Simple and double Hurwitz numbers](simple-and-double-hurwitz-numbers.md)
- [Symmetric fundamental bidifferential](is-fundamental-bidifferential.md)

## Sources

- B. Eynard, M. Mulase, and B. Safnuk, *The Laplace transform of the cut-and-join equation and the Bouchard–Mariño conjecture on Hurwitz numbers*, Publ. Res. Inst. Math. Sci. 47 (2011), pp. 629–670, §3, Proposition 3.6, (3.9), and §4, Remark 4.5, (4.9), [arXiv:0907.5224v3](https://arxiv.org/pdf/0907.5224).
