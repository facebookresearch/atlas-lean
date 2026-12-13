# Plumb two-wave instability of the resting stratosphere (QBO)

In the Holton–Lindzen–Plumb model, two damped internal gravity waves with opposite phase speeds force the stratospheric mean flow. Strong enough wave forcing destabilizes the resting state, and its finite-amplitude evolution gives the periodically descending wind reversals of the quasi-biennial oscillation.

Let $\bar u(z,t)$ be the zonal-mean wind on $0<z<D$, with constant density $\rho_0$, diffusivity $\nu>0$, and boundary conditions $\bar u(0,t)=\bar u(D,t)=0$. Two waves of zonal wavenumber $k>0$ and phase speeds $\pm c$, $c>0$, enter at $z=0$ with momentum fluxes $\pm F_0$, $F_0>0$. They are damped at rate $\alpha>0$ in a stratification of buoyancy frequency $N$, so that

$$
F_\pm(z,t)=\pm F_0\exp\Big(-\int_0^z\frac{\alpha N}{k\,(c\mp\bar u(z',t))^2}\,dz'\Big),
$$

$$
\partial_t\bar u=\nu\,\partial_z^2\bar u-\frac{1}{\rho_0}\partial_z\big(F_++F_-\big),
$$

while $|\bar u|<c$. The resting state $\bar u\equiv0$ is a steady solution, because the two fluxes cancel.

1. (Linearization.) Set $\lambda=\alpha N/(kc^2)$ and $\mu=4\alpha NF_0/(\rho_0kc^3)$. Small perturbations $u$ of the resting state satisfy

    $$
    \partial_tu=\mathcal{L}_\mu u:=\nu\,\partial_z^2u+\mu\,\partial_z\Big(e^{-\lambda z}\int_0^zu(z',t)\,dz'\Big),\qquad u(0,t)=u(D,t)=0.
    $$

    Where $u>0$, the eastward wave ($+c$) is damped more strongly and the westward wave ($-c$) more weakly. Net eastward momentum is deposited there, so the wave drag reinforces the perturbation.

2. (Stability for weak forcing.) If

    $$
    \mu<\frac{\sqrt2\,\pi\,\nu}{D^2},
    $$

    then every solution of the linearized problem decays exponentially in $L^2(0,D)$, so the resting state is linearly stable.

3. (Instability for strong forcing.) $\mathcal{L}_\mu$ has compact resolvent on $L^2(0,D)$. For fixed $\nu$, $\lambda$ and $D$, there is a finite critical $\mu_c$ such that $\mathcal{L}_\mu$ has an eigenvalue with positive real part for $\mu>\mu_c$. The resting atmosphere is then unstable to a growing mean-flow shear.

4. (Finite-amplitude oscillation.) Beyond the critical forcing, Plumb's solutions of the full nonlinear problem settle into a self-sustained periodic oscillation. Shear zones of alternating sign form aloft and descend toward $z=0$, where diffusion destroys them. Wave absorption at the critical levels $\bar u=\pm c$ drives the reversals, with a period set by $F_0$, $\alpha$, $c$ and $\nu$ rather than by any periodic forcing.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. R. Holton and R. S. Lindzen, An updated theory for the quasi-biennial cycle of the tropical stratosphere, *Journal of the Atmospheric Sciences* 29 (1972), pp. 1076-1080, [DOI:10.1175/1520-0469(1972)029<1076:autftq>2.0.co;2](https://doi.org/10.1175/1520-0469(1972)029<1076:autftq>2.0.co;2).
- R. A. Plumb, The interaction of two internal waves with the mean flow: implications for the theory of the quasi-biennial oscillation, *Journal of the Atmospheric Sciences* 34 (1977), pp. 1847-1858, [DOI:10.1175/1520-0469(1977)034<1847:tiotiw>2.0.co;2](https://doi.org/10.1175/1520-0469(1977)034<1847:tiotiw>2.0.co;2).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press, 2017, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
