# The relaxation in integral form

For a rate `α`, an initial value `z₀`, a time `T ≥ 0`
and a forcing term `P` interval integrable on `[0, T]`,
`relaxation α P z₀ T = z₀ + ∫₀ᵀ (P(s) - α relaxation α P z₀ s) ds`: the relaxation solves
`z' = P - α z`, `z(0) = z₀`, in integral form, with no continuity of `P`.

## Sources

- standard (the variation-of-constants formula); here derived from the Carathéodory solutions of `x' = A x + B u` (`MathlibExt.Analysis.ODE.Caratheodory`) for `A = -α`, `B = 1`.
