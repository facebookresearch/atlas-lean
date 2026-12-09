# Admissible control

A control with bound `uMax` is a Lebesgue-measurable function
`u : ℝ → ℝ` with `0 ≤ u(t) ≤ uMax` at every time `t`: a representative, with values in
`[0, uMax]` everywhere, of an element of `L^∞(0, ∞; [0, uMax])`. Only its values on `[0, ∞)`
enter the dynamics, where it lowers the transmission rate from `β` to `β - u(t)`.

## Sources

- Freddi and Goreac, arXiv:2306.10513, Section 1 (the control set `U`).
