# Manabe–Strickler heat budget for a convective layer

Consider one step of the Manabe–Strickler adjustment. Take a layer whose lapse rate would exceed the prescribed critical value without adjustment. Let $0<p_t<p_b\leq p_s$ be the pressures at its top, its base and the ground, respectively. Take constant $c_p>0$ (air’s isobaric specific heat) and $g>0$ (gravitational acceleration).

Write $R,N:[p_t,p_b]\to\mathbb R$ for the radiative and adjusted net temperature tendencies at this step, respectively, both integrable in pressure $p$. Let $S_0,F_0\in\mathbb R$ denote the surface solar flux counted positive downwards and the surface longwave flux counted positive upwards, both net. In $F_0$, use the updated ground temperature rather than the initial one for upward emission. The surface stores no heat.

The **layer heat-budget condition** on $N$ is

$$
\frac{c_p}{g}\int_{p_t}^{p_b}N(p)\,dp
=\frac{c_p}{g}\int_{p_t}^{p_b}R(p)\,dp
+\begin{cases}
S_0-F_0,& p_b=p_s,\\
0,& p_b<p_s.
\end{cases}
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Manabe and R. F. Strickler, [*Thermal Equilibrium of the Atmosphere with a Convective Adjustment*](https://www.gfdl.noaa.gov/bibliography/related_files/sm6401.pdf), J. Atmos. Sci. 21 (1964), §2b, p. 363, numerical procedure 1, (2)–(4), footnote 1 and (5a). The two cases combine (4) and (5a), with $p_t,p_b,p_s$ for the layer and surface pressures and the time index suppressed. Footnote 1 specifies the time level for emission. This defines only the budget constraint, not the lapse-rate condition (2) or the iteration.
