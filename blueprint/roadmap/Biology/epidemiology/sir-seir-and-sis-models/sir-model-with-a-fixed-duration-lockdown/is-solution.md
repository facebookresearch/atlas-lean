# Controlled SIR system

`(S, I)` solves `S' = -u(t) β S I`, `I' = u(t) β S I - γ I` on
`[0, ∞)` with contact control `u`, in integral (Carathéodory) form: `S` and `I` are continuous on
`[0, ∞)`, the incidence `u β S I` is interval integrable on every `[0, t]`, and for every `t ≥ 0`

`S(t) = S(0) - ∫₀ᵗ u(s) β S(s) I(s) ds`,  `I(t) = I(0) + ∫₀ᵗ (u(s) β S(s) I(s) - γ I(s)) ds`.

The integral form admits controls that are only measurable and bounded, such as bang-bang
lockdowns, at whose switching times the derivatives of `S` and `I` jump. If `u` is constant on
an open interval `(a, b) ⊆ (0, ∞)`, then at every `t ∈ (a, b)` both `S` and `I` are
differentiable and satisfy the equations (`IsSolution.hasDerivAt_of_eqOn`). The
integrability field rules out Lean's value `0` for the integral of a non-integrable function.
Only the values of `u` on `[0, ∞)` enter, through integrals, so changing `u` on a null set does
not change the solutions.

## Sources

- P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic final size?*, arXiv:2009.14648 (2020), Section 2, system (1).
