# Opposite radial drifts of dust and gas

Consider the steady, local Keplerian drag model without vertical motion, self-gravity or viscosity. Let $\Omega>0$ be orbital frequency, $V_K>0$ circular speed, $\rho_g,\rho_d>0$ gas and dust densities, $t_s>0$ the stopping time and $2\eta\Omega V_K$ the outward gas acceleration due to pressure, with $\eta>0$. Put $\epsilon=\rho_d/\rho_g$ and $T=\Omega t_s$.

For $i=d,g$ let $u_i$ be the radial velocity (positive outward) and $v_i$ the azimuthal velocity relative to the Keplerian shear. The constant offsets are governed by the linear balance

$$
\begin{aligned}
0&=2\Omega v_d-(u_d-u_g)/t_s,&
0&=-\Omega u_d/2-(v_d-v_g)/t_s,\\
0&=2\Omega v_g+2\eta\Omega V_K+\epsilon(u_d-u_g)/t_s,&
0&=-\Omega u_g/2+\epsilon(v_d-v_g)/t_s.
\end{aligned}
$$

With $B=(1+\epsilon)^2+T^2$, its unique solution is

$$
(u_d,u_g)=\frac{2\eta V_K T}{B}(-1,\epsilon),\qquad
(v_d,v_g)=-\frac{\eta V_K}{B}(1+\epsilon,1+\epsilon+T^2).
$$

In particular $u_d<0<u_g$ and $\rho_d u_d+\rho_g u_g=0$. The assertion is for this local system, not for the full nonlinear radial equations.

## Depends on

- [Planar incompressible shearing sheet](planar-shearing-sheet.md)

## Proof depends on

None.

## Sources

The main result is derived here. The following credits are for definitions and conventions only.

- [A. N. Youdin and J. Goodman, *Streaming instabilities in protoplanetary disks*, arXiv:astro-ph/0409263v1 (2004), §2, (3)–(4), (7), p. 5, and §2.1, (16), p. 7, drag and pressure conventions; $\rho_d=\rho_p$, $T=\tau_s$][youdinGoodman2004streamingv1].
- [P. J. Armitage, *Lecture notes on accretion disk physics*, arXiv:2201.07262v1 (2022), §II.C, (17), (22), p. 4, Keplerian shear convention][armitage2022diskv1].

[youdinGoodman2004streamingv1]: https://arxiv.org/abs/astro-ph/0409263v1
[armitage2022diskv1]: https://arxiv.org/abs/2201.07262v1
