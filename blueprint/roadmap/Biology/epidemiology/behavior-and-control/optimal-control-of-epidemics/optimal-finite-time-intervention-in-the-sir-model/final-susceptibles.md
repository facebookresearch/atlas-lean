# Final Susceptibles

The eventual susceptible fraction of the uncontrolled continuation from `(x, y)`.
It is the susceptible limit supplied by `IsSolution.tendsto_final_size` for a normalized
SIR solution with transmission rate `γ * σ₀` and initial removed fraction `1 - x - y`.
The value outside the nonnegative epidemiological parameter domain is set to zero.
