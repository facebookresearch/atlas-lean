# Lifting condensation level, level of free convection, and equilibrium level

For a moist air parcel lifted adiabatically through a hydrostatic environmental profile, the lifting condensation level marks the onset of saturation, while the level of free convection and equilibrium level bound the layer of positive parcel buoyancy.

Let $p(z) > 0$ and $T_{v,e}(z) > 0$ be continuous hydrostatic environmental pressure and virtual-temperature profiles on $[z_0, z_{\mathrm{top}}]$. Consider a parcel starting at altitude $z_0$ with temperature $T_0 > 0$ and unsaturated vapor mixing ratio $r_0 \in (0, r_s(T_0, p(z_0)))$.

**Lifting condensation level ($z_{\mathrm{LCL}}$).** Ascend dry-adiabatically at constant mixing ratio $r_0$ and constant dry potential temperature $\theta_0$ until saturation is first reached:

$$
z_{\mathrm{LCL}} = \inf\bigl\{z \ge z_0 : r_s\bigl(T_{\mathrm{dry}}(z), p(z)\bigr) \le r_0\bigr\},
$$

where $T_{\mathrm{dry}}(z)$ follows the dry adiabat from $(z_0, T_0)$ and $r_s$ is the [saturation mixing ratio](saturation-mixing-ratio-and-specific-humidity.md).

**Parcel virtual-temperature profile ($T_{v,p}$).** Above $z_{\mathrm{LCL}}$, the parcel ascends along the [saturated adiabat](moist-adiabatic-lapse-rate.md) with mixing ratio $r_s(T_p(z), p(z))$, defining the continuous parcel buoyancy $B(z) = g\,(T_{v,p}(z) - T_{v,e}(z))/T_{v,e}(z)$ analogously to [dry parcel buoyancy](../static-stability-of-a-dry-atmosphere/potential-temp-buoyancy-accel.md).

**Level of free convection ($z_{\mathrm{LFC}}$) and equilibrium level ($z_{\mathrm{EL}}$).** When the parcel becomes positively buoyant above $z_{\mathrm{LCL}}$, $z_{\mathrm{LFC}} \ge z_{\mathrm{LCL}}$ is the lowest altitude above which $B(z) > 0$ on a nonempty open interval, and $z_{\mathrm{EL}} > z_{\mathrm{LFC}}$ is the first altitude above $z_{\mathrm{LFC}}$ where $B(z)$ returns to zero:

$$
z_{\mathrm{EL}} = \inf\bigl\{z > z_{\mathrm{LFC}} : T_{v,p}(z) \le T_{v,e}(z)\bigr\}.
$$

## Depends on

- [Saturation mixing ratio, specific humidity, and virtual temperature](saturation-mixing-ratio-and-specific-humidity.md)
- [Saturated (moist) adiabatic lapse rate and comparison with the dry adiabat](moist-adiabatic-lapse-rate.md)
- [Buoyancy acceleration of a displaced dry parcel](../static-stability-of-a-dry-atmosphere/potential-temp-buoyancy-accel.md)

## Proof depends on

None.

## Sources

- K. A. Emanuel, *Atmospheric Convection*, Oxford University Press (1994), Section 6.1 and Section 6.3, [OUP](https://global.oup.com/academic/product/atmospheric-convection-9780195066302).
- C. F. Bohren and B. A. Albrecht, *Atmospheric Thermodynamics*, Oxford University Press (1998), Section 6.10, [OUP](https://global.oup.com/academic/product/atmospheric-thermodynamics-9780195099041).
