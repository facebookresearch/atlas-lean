# A steady dust profile on elliptical streamlines

In a Keplerian sheet with orbital frequency $\Omega>0$, let $\chi>2$, $\omega=\Omega\sqrt{3/(\chi^2-1)}$ and $\mathbf u=(\omega y/\chi,-\omega\chi x)$. Let $h$ be the gas enthalpy with gradients given by the elliptical vortex force balance. Take an isothermal gas with sound speed $c_s>0$, constant diffusivity $D>0$ and constant friction time $t_f\ge0$.

In the dust model to first order in friction time, the effective velocity including the gas-density contribution to diffusion is

$$
\mathbf v=\mathbf u+(t_f+D/c_s^2)\nabla h.
$$

Write $H=c_s/\Omega$, $\delta=D/(c_s H)$, $\mathrm{St}=\Omega t_f$, and $b=\omega/\Omega$. Use the positive scale factor $f$ given by

$$
f^2=2b\chi-\frac{2b^2+3}{1+\chi^{-2}},\qquad
H_V=\frac{H}{f}\sqrt{\frac{\delta}{\mathrm{St}+\delta}} .
$$

For any central density $\rho_0>0$, the dust density

$$
\rho_d(x,y)=\rho_0\exp\!\left(-\frac{x^2+y^2/\chi^2}{2H_V^2}\right)
$$

satisfies the full planar steady equation $D\Delta\rho_d-\nabla\cdot(\rho_d\mathbf v)=0$ in the vortex core, without an angular average. Here $\nabla$, divergence and the Laplacian use the Cartesian coordinates $x,y$.

## Depends on

- [Force balance inside an elliptical vortex](elliptical-vortex.md)
- [Scale height and column density of an isothermal disk](../isothermal-vertical-column.md)

## Proof depends on

None.

## Sources

- [W. Lyra and M.-K. Lin, *Steady state of dust distributions in disk vortices: Observational predictions and applications to transitional disks*, arXiv:1307.3770v2 (2013; ApJ acceptance recorded on the listing, read 2026-12-21), §2, pp. 2–3, (1)–(16); §3, (18)–(19); §4.1, (31)–(35), p. 5; §§5.3–5.3.1, p. 6; $t_f=\tau_f$, $b=\omega_V$][lyraLin2013vorticesv2].

[lyraLin2013vorticesv2]: https://arxiv.org/abs/1307.3770v2
