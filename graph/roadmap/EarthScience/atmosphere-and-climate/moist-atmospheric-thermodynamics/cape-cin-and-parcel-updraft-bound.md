# Convective available potential energy (CAPE), CIN, and parcel updraft velocity bound

For an undiluted hydrostatic moist parcel ascending through its positively buoyant layer without drag, entrainment, condensate loading, or perturbation pressure gradients, the gain in specific vertical kinetic energy equals the Convective Available Potential Energy (CAPE), giving the updraft bound $w_{\max} = \sqrt{2\,\mathrm{CAPE}}$.

Let $g > 0$, let $T_{v,p}, T_{v,e} \in C([z_0, z_{\mathrm{EL}}])$ be positive parcel and environmental virtual-temperature profiles with [LFC and EL](lcl-lfc-and-equilibrium-level.md) $z_0 \le z_{\mathrm{LFC}} < z_{\mathrm{EL}}$ such that $T_{v,p}(z) \ge T_{v,e}(z)$ on $[z_{\mathrm{LFC}}, z_{\mathrm{EL}}]$, and write the continuous [buoyancy acceleration](../static-stability-of-a-dry-atmosphere/potential-temp-buoyancy-accel.md) $B(z) = g\,(T_{v,p}(z) - T_{v,e}(z))/T_{v,e}(z)$. Define **Convective Available Potential Energy (CAPE)** and **Convective Inhibition (CIN)** by

$$
\mathrm{CAPE} = \int_{z_{\mathrm{LFC}}}^{z_{\mathrm{EL}}} B(z)\,dz \ge 0, \qquad \mathrm{CIN} = -\int_{z_0}^{z_{\mathrm{LFC}}} B(z)\,dz.
$$

Suppose a parcel ascends monotonically with vertical speed $w$ continuous on $[z_{\mathrm{LFC}}, z_{\mathrm{EL}}]$ and $C^1$ on $(z_{\mathrm{LFC}}, z_{\mathrm{EL}}]$, satisfying $w(z) > 0$ on $(z_{\mathrm{LFC}}, z_{\mathrm{EL}}]$, $w^2 \in C^1([z_{\mathrm{LFC}}, z_{\mathrm{EL}}])$, and the undiluted vertical kinetic-energy balance driven solely by buoyancy acceleration:

$$
\frac{d}{dz}\!\left(\frac{1}{2}w(z)^2\right) = B(z) \qquad \text{on } [z_{\mathrm{LFC}}, z_{\mathrm{EL}}]
$$

(equivalently $w(z)\,dw/dz = B(z)$ on $(z_{\mathrm{LFC}}, z_{\mathrm{EL}}]$; writing the balance in terms of $\frac{1}{2}w^2$ avoids a derivative singularity when $w(z_{\mathrm{LFC}}) = 0$ and $B(z_{\mathrm{LFC}}) > 0$). Then integrating from $z_{\mathrm{LFC}}$ to $z_{\mathrm{EL}}$ gives the exact work–energy identity

$$
\frac{1}{2}w(z_{\mathrm{EL}})^2 - \frac{1}{2}w(z_{\mathrm{LFC}})^2 = \mathrm{CAPE}.
$$

In particular, when $w(z_{\mathrm{LFC}}) = 0$, the terminal updraft speed at the equilibrium level is $w_{\max} = \sqrt{2\,\mathrm{CAPE}}$; any continuous nonnegative drag or condensate-loading deceleration $D(z) \ge 0$ subtracting from the right-hand side yields $w(z_{\mathrm{EL}}) \le \sqrt{2\,\mathrm{CAPE}}$.

## Depends on

- [Lifting condensation level, level of free convection, and equilibrium level](lcl-lfc-and-equilibrium-level.md)
- [Buoyancy acceleration of a displaced dry parcel](../static-stability-of-a-dry-atmosphere/potential-temp-buoyancy-accel.md)

## Proof depends on

- [Lifting condensation level, level of free convection, and equilibrium level](lcl-lfc-and-equilibrium-level.md)
- [Buoyancy acceleration of a displaced dry parcel](../static-stability-of-a-dry-atmosphere/potential-temp-buoyancy-accel.md)

## Sources

- K. A. Emanuel, *Atmospheric Convection*, Oxford University Press (1994), Section 6.3, [OUP](https://global.oup.com/academic/product/atmospheric-convection-9780195066302).
- J. R. Holton and G. J. Hakim, *An Introduction to Dynamic Meteorology*, 5th ed., Academic Press (2013), Section 9.5, [DOI:10.1016/C2009-0-63394-8](https://doi.org/10.1016/C2009-0-63394-8).
