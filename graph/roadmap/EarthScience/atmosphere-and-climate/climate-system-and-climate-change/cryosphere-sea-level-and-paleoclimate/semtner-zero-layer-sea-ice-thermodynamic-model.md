# Semtner zero-layer sea-ice thermodynamic balance and equilibrium thickness

The Semtner zero-layer sea-ice model is defined by an ice slab with no heat capacity, linear internal conduction, a surface energy balance that sets the upper-surface temperature or surface melt, and basal growth driven by the conductive flux minus the ocean heat flux; with positive ocean heat flux and a cold surface it has an explicit equilibrium thickness.

Let the ice have thickness $h > 0$, conductivity $k_i > 0$, density $\rho_i > 0$ and latent heat of fusion $L_f > 0$, floating on ocean at freezing temperature $T_f > 0$, with upward ocean heat flux $F_w$ into the ice base. Let $F_{\mathrm{atm}}(T_0)$ denote the net downward energy flux from the atmosphere into the upper surface at surface temperature $T_0 > 0$ (absorbed shortwave $(1 - \alpha_{\mathrm{ice}})F_{\mathrm{sw}}$, downward longwave, minus emission $\epsilon\sigma T_0^4$, plus turbulent fluxes), a continuous strictly decreasing function of $T_0$, and let $T_m \ge T_f$ be the melting temperature of the surface.

**Definition (zero-layer model).** With conductive flux $F_c(T_0, h) = k_i(T_f - T_0)/h$ upward through the ice (linear profile, ice heat capacity neglected), the surface balance function $\Sigma_h(T_0) = F_{\mathrm{atm}}(T_0) + F_c(T_0, h)$ is continuous and strictly decreasing in $T_0$. The zero-layer model is defined by:

**1. Surface temperature.** If $\Sigma_h(T_m) \le 0$ and $\Sigma_h$ is positive somewhere in $(0, T_m]$, the surface temperature $T_0 \in (0, T_m]$ is the unique root of $\Sigma_h$, and there is no surface melt. If $\Sigma_h(T_m) > 0$, then $T_0 = T_m$ and the surface melts at the rate $\rho_i L_f\,(dh/dt)_{\mathrm{top}} = -\Sigma_h(T_m) < 0$.

**2. Basal growth.** $\rho_i L_f\,(dh/dt)_{\mathrm{bot}} = F_c(T_0, h) - F_w$.

**3. Thickness.** $dh/dt = (dh/dt)_{\mathrm{top}} + (dh/dt)_{\mathrm{bot}}$, with $(dh/dt)_{\mathrm{top}} = 0$ when there is no surface melt.

**Theorem (equilibrium thickness).** Suppose $F_w > 0$, the surface is not melting, and $-F_w$ is a value of $F_{\mathrm{atm}}$ at some $T_0^{\ast} < T_f$. Then at a non-melting equilibrium the basal condition $F_c = F_w$ and the surface balance $F_{\mathrm{atm}}(T_0) = -F_c$ together force $T_0 = T_0^{\ast}$, and the thickness is

$$
h_{\mathrm{eq}} = \frac{k_i\,(T_f - T_0^{\ast})}{F_w} > 0 .
$$

Conversely, at $h = h_{\mathrm{eq}}$ the surface balance $\Sigma_{h_{\mathrm{eq}}}(T_0^{\ast}) = -F_w + F_w = 0$ has the root $T_0^{\ast} < T_f \le T_m$, so this thickness is a non-melting equilibrium.

If instead the surface temperature is held at a fixed value $T_0 < T_f$, basal growth $\rho_i L_f\,dh/dt = k_i(T_f - T_0)/h - F_w$ is strictly decreasing in $h$, so every $h > 0$ tends monotonically to $k_i(T_f - T_0)/F_w$; with the surface temperature determined by the surface balance this stability is not automatic and depends on how the root $T_0$ varies with $h$.

**Relation to Stefan growth.** With $F_w = 0$, no surface melt, and a prescribed surface-temperature history $T_0(t) \le T_f$, the model reduces to [Stefan's growth law](stefan-conductive-sea-ice-growth-law.md), and the thickness grows without bound exactly when $\int_0^\infty\bigl(T_f - T_0(t)\bigr)\,dt = \infty$. Under the surface balance itself, growth can stop or reverse even with $F_w = 0$: for example, if $T_m = T_f$ and $F_{\mathrm{atm}}(T) = b(T_f - T)$ with $b > 0$, the root is $T_0 = T_f$ for every $h$, so $F_c = 0$ and the thickness stays constant.

Scope: Semtner's full model adds layers with heat capacity and brine pockets; the zero-layer version is used when the thermal adjustment time of the ice is short compared with the forcing period. Eisenman and Wettlaufer use a closely related single-column energy balance to show how the albedo contrast between ice and open water produces threshold behavior; snow, leads and dynamics are omitted here.

## Depends on

- [Stefan quasi-steady conductive sea-ice growth law](stefan-conductive-sea-ice-growth-law.md)

## Proof depends on

- [Stefan quasi-steady conductive sea-ice growth law](stefan-conductive-sea-ice-growth-law.md)

## Sources

- A. J. Semtner Jr., A Model for the Thermodynamic Growth of Sea Ice in Numerical Investigations of Climate, J. Phys. Oceanogr. 6 (1976), 379–389, [DOI:10.1175/1520-0485(1976)006<0379:AMFTTG>2.0.CO;2](https://doi.org/10.1175/1520-0485%281976%29006%3C0379:AMFTTG%3E2.0.CO;2)
- I. Eisenman and J. S. Wettlaufer, Nonlinear threshold behavior during the loss of Arctic sea ice, Proc. Natl. Acad. Sci. USA 106 (2009), 28–32, [DOI:10.1073/pnas.0806887106](https://doi.org/10.1073/pnas.0806887106)
