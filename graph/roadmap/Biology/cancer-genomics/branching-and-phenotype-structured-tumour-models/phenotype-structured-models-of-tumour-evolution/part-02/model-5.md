# Model

The reduced PDE model of leukaemic stem cells (Approximation 3 of the source), as its
parameters and feedback functions: maturation speed `ρd > 0`, net division rate `b > 0`, the rate
`α x A` at which proliferating cells of maturity `x ∈ [0, 1]` return to quiescence when there are
`A ≥ 0` quiescent cells, and the activation rate `ω y` of quiescent cells when there are `y ≥ 0`
proliferating cells in total. The feedback functions are continuous, positive, strictly
decreasing (in `A` for `α`) and tend to zero, on the biological domain `x ∈ [0, 1]`, `A, y ≥ 0`;
their values elsewhere play no role.
