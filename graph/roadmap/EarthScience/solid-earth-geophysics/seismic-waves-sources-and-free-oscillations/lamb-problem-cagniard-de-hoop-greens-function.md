# Lamb's problem and the Cagniard–de Hoop method

The transient response of an elastic half-space to an impulsive load is obtained in closed form by deforming the transform integral onto a path along which the exponent is real time. This exhibits the P, S and Rayleigh arrivals, and the Rayleigh pulse propagates without change of shape.

Let $\hat f(s)=\int_0^\infty f(t)e^{-st}\,dt$ for $s>0$, and let $z\ge0$ be depth in a homogeneous isotropic half-space with P speed $\alpha$, S speed $\beta<\alpha$ and density $\rho$. For $v\in\{\alpha,\beta\}$ put $\gamma_v(p)=(v^{-2}-p^2)^{1/2}$, analytic in the $p$-plane cut along the real intervals $|p|\ge1/v$, with $\mathrm{Re}\,\gamma_v>0$ on the imaginary axis.

1. (Cagniard–de Hoop inversion) Let $F$ be analytic in the cut plane, with $F(\bar p)=\overline{F(p)}$ and $F(p)=O(|p|^{N})$ as $|p|\to\infty$ for some $N$, and with no singularities other than the cuts and real poles $|p|>1/v$. For $x\ge0$, $z>0$ and $r=\sqrt{x^2+z^2}$ suppose

    $$\hat U(x,z,s)=\frac{1}{2\pi i}\int_{-i\infty}^{i\infty}F(p)\,e^{-s(px+\gamma_v(p)z)}\,dp\quad\text{for all}\quad s>0.$$

    For $t\ge r/v$ the equation $px+\gamma_v(p)z=t$ has the root

    $$p(t)=\frac{xt+iz\sqrt{t^2-r^2/v^2}}{r^2}$$

    in the first quadrant. Then

    $$U(x,z,t)=\frac{1}{\pi}\,H\!\left(t-\frac{r}{v}\right)\mathrm{Im}\!\left[F(p(t))\,\frac{dp(t)}{dt}\right].$$

2. (Lamb's problem) For an impulsive vertical line load on the free surface $z=0$, every component of the displacement and stress is a finite sum of terms of the form in item 1, with $v=\alpha$ or $v=\beta$, plus head-wave terms along the cuts. Each term has the Rayleigh denominator

    $$\mathcal R(p)=(\beta^{-2}-2p^2)^2+4p^2\gamma_\alpha(p)\gamma_\beta(p).$$

3. (Rayleigh pole) In the cut plane, $\mathcal R$ vanishes exactly at $p=\pm1/c_R$, where $c_R\in(0,\beta)$ is the unique Rayleigh-wave speed. On the surface $z=0$ the displacement vanishes for $t<|x|/\alpha$, has arrivals at $t=|x|/\alpha$ and $t=|x|/\beta$, and contains a Rayleigh contribution of the form $g(t-|x|/c_R)$ that comes from the residue at the pole. The pulse shape $g$ does not depend on $|x|$, so the two-dimensional Rayleigh pulse propagates without geometric spreading.

## Depends on

- [Rayleigh surface-wave dispersion equation](../../../Physics/elasticity-and-structures/linear-elastostatics/rayleigh-surface-wave-dispersion-equation.md)
- [Helmholtz P- and S-wave decomposition in elastodynamics](../../../Physics/elasticity-and-structures/linear-elastostatics/helmholtz-p-and-s-wave-decomposition-in-elastodynamics.md)

## Proof depends on

- [Helmholtz P- and S-wave decomposition in elastodynamics](../../../Physics/elasticity-and-structures/linear-elastostatics/helmholtz-p-and-s-wave-decomposition-in-elastodynamics.md)
- [Rayleigh surface-wave dispersion equation](../../../Physics/elasticity-and-structures/linear-elastostatics/rayleigh-surface-wave-dispersion-equation.md)

## Sources

- H. Lamb, On the propagation of tremors over the surface of an elastic solid, *Philosophical Transactions of the Royal Society of London A* 203 (1904), pp. 1–42, [DOI:10.1098/rsta.1904.0013](https://doi.org/10.1098/rsta.1904.0013), credited for items 2 and 3, as presented in K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002), §6.3, pp. 209–218, and §6.4, pp. 218–235 (not read; unverified).
- A. T. de Hoop, A modification of Cagniard's method for solving seismic pulse problems, *Applied Scientific Research B* 8 (1960), pp. 349–356, [DOI:10.1007/bf02920068](https://doi.org/10.1007/bf02920068), credited for the contour modification in item 1, as presented in K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002), §6.4, pp. 218–235 (not read; unverified).
- K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002), §6.4, pp. 218–235, for items 1 to 3, and §6.3, pp. 209–218, for the Rayleigh pole in item 3 (not read; unverified).
