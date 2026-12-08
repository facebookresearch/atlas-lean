# Control Payoff

Expected terminal absolute value minus half the expected quadratic control cost.
With `u s = (s - t).toNNReal`, `D ω = ∫ s in t..1, γ s * a (u s) ω` and
`C ω = ∫ s in t..1, γ s * (a (u s) ω)^2`, the value is
`∫ ω, |x + B 1 ω - B t.toNNReal ω + D ω| ∂P - (1/2) * ∫ ω, C ω ∂P`.
This is a formula for the supplied measure `P`; no probability assumption is made.
