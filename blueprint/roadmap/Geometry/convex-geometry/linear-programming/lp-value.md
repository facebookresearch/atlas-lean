# Linear programming

The primal LP value function `V(b) = max {c ⬝ᵥ x | x ≥ 0, A *ᵥ x ≤ b}`,
as an extended real: the supremum of the primal objective values over the
primal-feasible `x`, hence `⊥` when no feasible `x` exists. When the primal is
feasible and bounded above, the supremum is attained, so this is the maximum
(see `MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality`).
