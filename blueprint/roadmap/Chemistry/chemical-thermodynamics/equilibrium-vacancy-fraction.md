# Equilibrium vacancy fraction

The reusable dilute equilibrium model agrees with
`x_v = A * exp (-H_v / (k_B * T))` and `n_v = A * N * exp (-H_v / (k_B * T))`.
All model parameters are positive; `vacancyCount` is defined as `N * vacancyFraction`.

`H_v` is energy per vacancy, not molar enthalpy, and uses the same energy unit as
`k_B * T.toReal`. The input `H_v / k_B` to `boltzmannFactor` and the absolute temperature
`T` are expressed in kelvin. The dimensionless prefactor `A` is outside the factor.
The count is a real-valued mean, not necessarily integral. No probability distribution or
quantitative dilution threshold is specified.

## Sources

- MIT OpenCourseWare, 3.091SC Introduction to Solid State Chemistry (Fall 2010), archived Lecture Notes #6, *The Imperfect Solid State*, p. 4, equation (2); p. 6 discusses dilute vacancy populations. The source uses sites per mole; the same ratio applies to a positive total site count.
