# Hoskins–Bretherton semigeostrophic frontogenesis

In the two-dimensional semigeostrophic model of a front under confluent horizontal strain, the problem becomes linear in geostrophic coordinates, and a surface discontinuity in buoyancy and along-front wind forms after a finite time.

Work on an $f$-plane with constant Coriolis parameter $f>0$, in a Boussinesq fluid between rigid horizontal lids $z=0$ and $z=H$. The flow is a uniform confluent deformation with strain rate $\alpha>0$ plus a disturbance that does not depend on the along-front coordinate $y$. Let $\phi(x,z,t)$ be the disturbance geopotential. The along-front geostrophic wind and the buoyancy are

$$
v_g=\frac{1}{f}\frac{\partial\phi}{\partial x},\qquad b=\frac{\partial\phi}{\partial z},
$$

so that $f\,\partial_z v_g=\partial_x b$ (thermal wind). The full velocity is $(-\alpha x+u_a,\ \alpha y+v_g,\ w)$, where $(u_a,w)$ is the incompressible ageostrophic circulation in the $(x,z)$ plane, with $w=0$ on both lids. Write $D/Dt=\partial_t+(-\alpha x+u_a)\partial_x+w\partial_z$. The semigeostrophic equations are

$$
\frac{Dv_g}{Dt}=-\alpha v_g-fu_a,\qquad \frac{Db}{Dt}=0,\qquad \frac{\partial u_a}{\partial x}+\frac{\partial w}{\partial z}=0.
$$

The Ertel potential vorticity is

$$
q=\Big(f+\frac{\partial v_g}{\partial x}\Big)\frac{\partial b}{\partial z}-\frac{\partial v_g}{\partial z}\frac{\partial b}{\partial x}.
$$

Define the geostrophic coordinates $X=x+v_g/f$, $Z=z$, $T=t$, and the modified potential $\Phi=\phi+\tfrac12v_g^2$, viewed as a function of $(X,Z,T)$.

Assume that initially $q\equiv q_0>0$ is uniform. Set $N^2=q_0/f$. Assume the initial buoyancy on the lids has the form $b(X,0,0)=\beta_0(X)$ and $b(X,H,0)=N^2H+\beta_H(X)$, where $\beta_0$ and $\beta_H$ are smooth with bounded derivatives and share the far-field limits $\beta_\pm$ as $X\to\pm\infty$, with $\beta_+\neq\beta_-$, with $\beta_0-\beta_\pm$ and $\beta_H-\beta_\pm$ integrable on the corresponding half-lines, and with $\int_{\mathbb{R}}\big(\beta_H(X)-\beta_0(X)\big)\,dX=0$. Assume also that initially $f+\partial_xv_g>0$ everywhere. Then:

1. $X$ moves with the geostrophic deformation alone, $DX/Dt=-\alpha X$. The potential vorticity stays uniform, $Dq/Dt=0$. The lid buoyancy evolves explicitly:

    $$
    b(X,0,T)=\beta_0\big(Xe^{\alpha T}\big),\qquad b(X,H,T)=N^2H+\beta_H\big(Xe^{\alpha T}\big).
    $$

2. One has $\partial_X\Phi=fv_g$ and $\partial_Z\Phi=b$. Uniform potential vorticity becomes the linear elliptic equation

    $$
    \frac{\partial^2\Phi}{\partial X^2}+\frac{f^2}{N^2}\frac{\partial^2\Phi}{\partial Z^2}=f^2\quad\text{in }\ \mathbb{R}\times(0,H),
    $$

    with Neumann data $\partial_Z\Phi=b$ on $Z=0,H$ and $\partial_X\Phi\to0$ as $|X|\to\infty$. For every $T\ge0$ this determines $\Phi$ up to an additive constant, and $\Phi$ is smooth in $(X,Z,T)$ for all $T\ge0$.

3. The physical position is $x=X-f^{-2}\partial_X\Phi$. The Jacobian

    $$
    J(X,Z,T)=\frac{\partial x}{\partial X}=1-\frac{1}{f^2}\frac{\partial^2\Phi}{\partial X^2}=\frac{f}{f+\partial_xv_g}
    $$

    satisfies $J\to1$ as $|X|\to\infty$ and is harmonic in the stretched variables $(X,NZ/f)$. Its minimum over the closed strip is therefore attained on a lid.

4. (Frontogenesis.) Let $T^*=\sup\{T\ge0:\ J>0\text{ on }\mathbb{R}\times[0,H]\times[0,T]\}$. Then $T^*<\infty$. For $0\le T<T^*$ the map $X\mapsto x$ is a diffeomorphism and the solution in physical space is smooth. As $T\uparrow T^*$, $J$ tends to zero at a point on $Z=0$ or $Z=H$, and there the relative vorticity $\partial_xv_g$ and the cross-front buoyancy gradient $\partial_xb=(\partial_Xb)/J$ become unbounded. A surface front, that is, a discontinuity of $b$ and $v_g$ along a lid, forms in finite time, while the solution in geostrophic coordinates stays smooth.

## Depends on

- [Off the equator, geostrophic balance determines the velocity](../../geophysical-fluid-dynamics/geostrophic-balance/geostrophic-velocity.md)
- [Thermal wind from hydrostatic and geostrophic balance](../../geophysical-fluid-dynamics/thermal-wind-balance/thermal-wind-of-hydrostatic.md)
- [Ertel's potential vorticity theorem](../../geophysical-fluid-dynamics/potential-vorticity-and-baroclinic-instability/ertel-potential-vorticity-conservation.md)

## Proof depends on

- [Thermal wind from hydrostatic and geostrophic balance](../../geophysical-fluid-dynamics/thermal-wind-balance/thermal-wind-of-hydrostatic.md)
- [Ertel's potential vorticity theorem](../../geophysical-fluid-dynamics/potential-vorticity-and-baroclinic-instability/ertel-potential-vorticity-conservation.md)

## Sources

- B. J. Hoskins and F. P. Bretherton, Atmospheric frontogenesis models: mathematical formulation and solution, *Journal of the Atmospheric Sciences* 29 (1972), pp. 11-37, [DOI:10.1175/1520-0469(1972)029<0011:afmmfa>2.0.co;2](https://doi.org/10.1175/1520-0469(1972)029<0011:afmmfa>2.0.co;2).
- M. J. P. Cullen, *A Mathematical Theory of Large-Scale Atmosphere/Ocean Flow*, Imperial College Press, 2006, [DOI:10.1142/p375](https://doi.org/10.1142/p375).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press, 2017, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
