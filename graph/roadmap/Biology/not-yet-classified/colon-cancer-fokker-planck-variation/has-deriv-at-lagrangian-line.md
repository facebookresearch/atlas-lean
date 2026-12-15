# Has Deriv At lagrangian Line

The exact first variation of the actual cost plus the tested forward residual along
`ε ↦ (f + ε g, Df + ε Dg, U + ε V)`, at zero with `p` and `f₀` fixed. The state term pairs
`g` with adjoint advection *without* a density multiplier. The dose term comes from
`doseResidualIntegrand` and *does* carry the density. This is a scalar line derivative,
not a derivative of the control-to-state map.
