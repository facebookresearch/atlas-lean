# Local exponential stability of a point

There are `r, C, α > 0` such that every
forward solution `x` of `x' = f(x)` with `‖x 0 - xs‖ < r` satisfies
`‖x t - xs‖ ≤ C * exp (-(α * t)) * ‖x 0 - xs‖` for all `t ≥ 0`.

The condition is relative to forward solutions, which are defined on all of `[0, ∞)`; it says
nothing about solutions that blow up in finite time. When every initial state near `xs` has a
forward solution, it agrees with Khalil's definition.

## Sources

- H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.5, Definition 4.5, Eq. (4.21) (p. 150), for an autonomous system with initial time `0` and the equilibrium shifted to `xs`.
