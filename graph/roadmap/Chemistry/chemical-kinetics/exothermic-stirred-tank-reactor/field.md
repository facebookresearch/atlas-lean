# Field

The concentration and temperature rates in the adiabatic tank are
```
(D * (Cin - C) - k₀ * exp(-Ea / (R * T)) * C,
 D * (Tin - T) + (-ΔH / ρCp) * k₀ * exp(-Ea / (R * T)) * C).
```
Only `T > 0` is physical. At `T = 0`, total division gives `1 / 0 = 0`, so `exp 0 = 1`
and the rate constant is `k₀`. The field there is
`(D * (Cin - C) - k₀ * C, D * Tin + (-ΔH / ρCp) * k₀ * C)`.
