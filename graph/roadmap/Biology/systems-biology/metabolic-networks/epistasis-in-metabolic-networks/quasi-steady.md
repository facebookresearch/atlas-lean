# Quasi Steady

Quasi-steady concentrations for the internal set `I` given the concentrations `s`: outside `I`
they are `s`; on `I` they are `-(internalMatrix k I)⁻¹` applied to the inflows
`u ↦ ∑ j ∉ I, k j u * s j`, so that the internal rates of change vanish. Here `internalMatrix k I`
is `generator k` restricted to `I × I`, and the definition is meant for it nonsingular.
