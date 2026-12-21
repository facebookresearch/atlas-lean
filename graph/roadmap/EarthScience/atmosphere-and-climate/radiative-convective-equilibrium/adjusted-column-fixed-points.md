# Fixed points of a discretised radiative–convective column

This node concerns existence, uniqueness and stability for the temperature update of a column with Manabe–Strickler convective adjustment. The [layer budget](convective-layer-heat-budget.md) is one constraint on each adjustment, not a specification of the whole update.

## Depends on

- [Manabe–Strickler heat budget for a convective layer](convective-layer-heat-budget.md)

## Proof depends on

None.

## Expansion

Specify the pressure grid, time step, surface balance and radiative heating law. Give the rule for selecting and readjusting layers, including what happens at exact equality with the prescribed threshold. Separate termination of the adjustment within one step from convergence of successive time steps. For a well-defined update, seek separate results on fixed points, their uniqueness and their stability. State which hypotheses still apply with [correlated-k transfer](correlated-k-longwave-flux-ordering.md) and prescribed clouds. Distinguish this extension from the original radiation scheme.

## Remarks

The source's claims beyond the statement above. Manabe and Strickler started their example from two isothermal profiles, one warm and one cold. They report a maximum difference of about $0.2$ degrees between the final temperatures at corresponding levels (§2c, p. 364, Fig. 1 and accompanying text).

## Sources

- S. Manabe and R. F. Strickler, [*Thermal Equilibrium of the Atmosphere with a Convective Adjustment*](https://www.gfdl.noaa.gov/bibliography/related_files/sm6401.pdf), J. Atmos. Sci. 21 (1964), §§2a–2c, pp. 362–364, (1)–(5b), the iteration after (5b) and Fig. 1; §3a, p. 364 (absorption bands and clouds).
