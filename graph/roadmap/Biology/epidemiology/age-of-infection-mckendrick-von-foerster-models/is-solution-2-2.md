# Solution of the time-since-immunization SIR model with `m` vaccines

For dosing rates
`p j t` (the controls, given as functions of time along the trajectory) and a time horizon
`Tend`:

* `S' = -ρ_S I S + R(t, T_R) + ∑_j V_j(t, T_j) - ∑_j p_j(t)` and
  `I' = (ρ_S S + ∫₀^{T_R} ρ_R R + ∑_j ∫₀^{T_j} ρ_j V_j) I - θ I - μ I` at every time
  `t ∈ [0, Tend]`, with one-sided derivatives at the endpoints (`HasDerivWithinAt` on
  `[0, Tend]`);
* `R` solves `∂ₜ R + ∂_τ R = -ρ_R(τ) R I` with `R(t, 0) = θ I(t)`, and each `V_j` solves
  `∂ₜ V_j + ∂_τ V_j = -ρ_j(τ) V_j I` with `V_j(t, 0) = p_j(t)`, along characteristics on
  `[0, Tend] × [0, ∞)` in the sense of `McKendrickVonFoerster.IsSolution`, with their own values
  at time `0` as initial profiles.

The transport identities are imposed at every age `τ ≥ 0`, also beyond the immunity windows,
where the equations for `S` and `I` do not read the densities.

## Sources

- R. M. Colombo and M. Garavello, *Infectious diseases spreading fought by multiple vaccines having a prescribed time effect*, Acta Biotheor. 71 (2023), article 1, doi:10.1007/s10441-022-09452-4; preprint arXiv:2112.14626, Section 3, eq. (3.4).
