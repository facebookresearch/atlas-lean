# Rooth three-box salinity equations in both overturning regimes

Rooth's three-box interhemispheric thermohaline model, with southern polar box 1,
equatorial box 2, and northern polar box 3. All parameters are real, and only the three box volumes `V1, V2, V3` are assumed positive
(in the physical model `S0, alpha, beta, k` are also taken positive). Polar temperatures
are fixed. The freshwater fluxes are unrestricted, and the signed equatorial freshwater flux
balances the two polar fluxes: `F2 = -(F1 + F3)`.

At the specified time `t`, assume the density-driven transport law and the fixed-volume
upwind salinity budgets. Positive transport denotes northern sinking, with surface flow
`1 → 2 → 3` and deep return `3 → 1`; negative transport denotes southern sinking, with
surface flow `3 → 2 → 1` and deep return `1 → 3`. The conditional donor salinities yield
the displayed Rooth equations in both regimes, including zero in the nonnegative branch.
The transport splits into thermal and haline contributions, and the volume-weighted total
salt has derivative zero at `t`. Conservation is stated pointwise. The two-box conventions
are those of
`stommel_exchange_sign` and `overturning_total_salt_deriv`; the reduced two-box dynamics are
recorded separately in `stommel_nondimensional_reduced_dynamics`.

## Sources

- C. Rooth, *Hydrology and ocean circulation*, Progress in Oceanography 11(2) (1982), 131–149, §3, https://doi.org/10.1016/0079-6611%2882%2990006-4; G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed. (2017), §21.3, https://doi.org/10.1017/9781107588417.
