# Resistance-in-series model for atmospheric dry deposition

The resistance-in-series model writes the dry-deposition flux of a gas as $F_d = -v_d\, C(z_r)$, with deposition velocity $v_d = (R_a + R_b + R_c)^{-1}$ built from positive aerodynamic, quasi-laminar sublayer and surface resistances, so that $v_d$ never exceeds the reciprocal of any single resistance.

Let $z_r > 0$ be a reference height in the atmospheric surface layer, $C(z_r) \ge 0$ the concentration (mass or molecules per unit volume) of a gas there, and take vertical fluxes positive upward. Assume a steady, horizontally homogeneous constant-flux surface layer, no chemical production or loss between $z_r$ and the surface, and a surface that acts as a perfect sink at the far end of the last resistance (effective concentration zero inside the absorbing surface).

**Definition.** The three resistances, each in $\mathrm{s\,m^{-1}}$, are

- the *aerodynamic resistance* $R_a(z_r) > 0$ to turbulent transport from $z_r$ down to the roughness sublayer; in neutral stratification $R_a = \ln(z_r/z_0)/(\kappa u_*)$, with roughness length $0 < z_0 < z_r$, friction velocity $u_* > 0$ and von Kármán constant $\kappa \approx 0.4$;
- the *quasi-laminar sublayer resistance* $R_b > 0$ to molecular diffusion across the thin layer next to surface elements, which depends on the molecular diffusivity of the gas;
- the *surface (canopy) resistance* $R_c > 0$ to uptake by stomata, cuticles, soil and water.

The *dry-deposition velocity* and the *dry-deposition flux* are

$$
v_d = \frac{1}{R_a + R_b + R_c}, \qquad F_d = -v_d\, C(z_r),
$$

so $v_d > 0$ and $F_d \le 0$ (a downward flux). As in an electric circuit, the same flux passes through each resistance in turn; with upward flux positive, the concentration drop across resistance $R_i$ is $-F_dR_i \ge 0$, and the three drops add to $C(z_r)$. A surface that does not take up the gas is the limit $R_c \to \infty$, in which $v_d \to 0$ and the flux vanishes.

Since $R_a + R_b + R_c$ strictly exceeds each of its terms, $v_d < \min\{1/R_a, 1/R_b, 1/R_c\}$: the slowest step limits deposition. A highly soluble or reactive gas such as $\mathrm{HNO_3}$ has $R_c \approx 0$ and deposits near the transport limit $(R_a + R_b)^{-1}$, while ozone over the ocean has a large effective surface resistance, set by its limited solubility and slow aqueous reactions, and deposits slowly. For a boundary layer of depth $h > 0$ in which the gas is well mixed and $v_d > 0$, the dry-deposition loss frequency is $v_d/h$ and the corresponding deposition lifetime is $h/v_d$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. L. Wesely, Parameterization of surface resistances to gaseous dry deposition in regional-scale numerical models, Atmos. Environ. 23 (1989), 1293–1304, [DOI:10.1016/0004-6981(89)90153-4](https://doi.org/10.1016/0004-6981%2889%2990153-4)
- J. H. Seinfeld and S. N. Pandis, Atmospheric Chemistry and Physics, 3rd ed., Wiley (2016), Section 19.2
