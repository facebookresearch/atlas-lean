# Rossby, Froude, Burger, and Ekman dimensionless numbers

For a rotating stratified flow with velocity scale $U$, horizontal scale $L$, depth scale $H$, Coriolis magnitude $f_0$, buoyancy frequency $N$ and kinematic viscosity $\nu$, we define the Rossby, Froude, Burger and Ekman numbers: positive ratios comparing inertia, stratification and friction with rotation.

Let $U, L, H, N, \nu > 0$ and let $f_0 = \lvert 2\Omega\sin\phi_0\rvert > 0$ be the magnitude of the Coriolis parameter at a reference latitude $\phi_0$ off the equator. Define

$$
\mathrm{Ro} = \frac{U}{f_0L}, \qquad \mathrm{Fr} = \frac{U}{NH}, \qquad \mathrm{Bu} = \left(\frac{NH}{f_0L}\right)^2, \qquad \mathrm{Ek} = \frac{\nu}{f_0H^2}.
$$

All four are dimensionless and strictly positive, and directly from the definitions $\mathrm{Bu} = (\mathrm{Ro}/\mathrm{Fr})^2$, since $\mathrm{Ro}/\mathrm{Fr} = NH/(f_0L)$.

For motions that evolve slowly compared with $f_0^{-1}$ and whose velocity varies on the chosen scales $L$ and $H$, a small Rossby number means the advective acceleration is small compared with the Coriolis force on those scales, and a small Froude number means vertical displacements are strongly inhibited by stratification; $\mathrm{Bu} = 1$ exactly when $L$ equals $NH/f_0$. These are scale comparisons, not balances: a spatially uniform inertial oscillation has arbitrarily small $U/(f_0L)$ yet is not geostrophic, because it evolves on the time scale $f_0^{-1}$. For a constant-viscosity Ekman boundary layer, the layer thickness is $\delta_E = \sqrt{2\nu/f_0} = H\sqrt{2\,\mathrm{Ek}}$, so a small Ekman number makes that layer thin compared with $H$.

## Depends on

- [Thin-atmosphere primitive equations and traditional Coriolis approximation](thin-atmosphere-primitive-equations-and-traditional-approximation.md)

## Proof depends on

None.

## Sources

- G. K. Vallis, Atmospheric and Oceanic Fluid Dynamics, 2nd ed., Cambridge University Press (2017), Section 2.8, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417)
- B. Cushman-Roisin and J.-M. Beckers, Introduction to Geophysical Fluid Dynamics, 2nd ed., Academic Press (2011), Chapter 4, [DOI:10.1016/B978-0-12-088759-0.00004-3](https://doi.org/10.1016/B978-0-12-088759-0.00004-3)
- G. K. Vallis, Atmospheric and Oceanic Fluid Dynamics, 2nd ed., Cambridge University Press (2017), Section 2.10, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417)
