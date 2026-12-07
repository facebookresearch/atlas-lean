# Lyapunov stability of a point

For every `ε > 0` there is `r > 0` such that every
forward solution `x` of `x' = f(x)` with `‖x 0 - xs‖ < r` satisfies `‖x t - xs‖ < ε` for all
`t ≥ 0`. A point is *unstable* when this fails.

The condition is relative to forward solutions, which are defined on all of `[0, ∞)`; it says
nothing about solutions that blow up in finite time. When every initial state near `xs` has a
forward solution, it agrees with Khalil's definition.

## Sources

- H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.1, Definition 4.1 (p. 112), with the equilibrium shifted from the origin to `xs`.
