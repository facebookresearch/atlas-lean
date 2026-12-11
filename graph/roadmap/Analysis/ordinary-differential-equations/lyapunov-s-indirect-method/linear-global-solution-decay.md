# Exponential stability of a Hurwitz linear system

Let `A` be a real square matrix all of
whose complex eigenvalues have negative real part (`A.IsHurwitz`). Then there are `C, α > 0` such
that every function `x : ℝ → ℝ^ι` with derivative `A x(t)` at every `t ≥ 0` satisfies
`‖x t‖ ≤ C e^{-α t} ‖x 0‖` for all `t ≥ 0` (sup norm on `ℝ^ι`).

## Sources

- H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.3 (stability of linear time-invariant systems `x' = A x` with `A` Hurwitz); derived here from `globalSolution_decay_of_hasFDerivAt` for the linear field `x ↦ A x`, using that multiples of solutions are solutions.
