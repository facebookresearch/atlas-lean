# Lyapunov's indirect method with existence of solutions

Let `f : ℝ^ι → ℝ^ι` (sup norm)
vanish at `x⋆`, be `C¹` at `x⋆`, and have Fréchet derivative at `x⋆` given by a Hurwitz matrix
`J` (every complex eigenvalue has negative real part). Then there are `δ, C, α > 0` such that
every state `x₀` with `‖x₀ - x⋆‖ < δ` is the initial state of a forward solution (a function
`x : ℝ → ℝ^ι` with `x 0 = x₀` and derivative `f (x t)` at every `t ≥ 0`), and every forward
solution with `x 0 = x₀` satisfies `‖x t - x⋆‖ ≤ C e^{-α t} ‖x₀ - x⋆‖` for all `t ≥ 0`.

## Sources

- H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §4.3, Theorem 4.7 (asymptotic stability under a Hurwitz Jacobian, for `C¹` fields); derived here from `globalSolution_decay_of_hasFDerivAt` and global existence for a Lipschitz extension of `f` (`MaximalSolutionWanted.ode_global_exists_of_global_lipschitz`).
