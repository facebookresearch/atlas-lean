# The nested counterfactual is a nested surgery with shared noise

In the linear SEM of the
mediation model (the coefficient matrix `coeffMatrix` on the nodes `X = 0`, `M = 1`, `Y = 2`) with
noise `e : Fin 3 → ℝ`, set the root `X := x` by replacing its noise `e 0` with `x`, and then apply
the surgery `do(M = M_{x'}(u))`, with the same noise `e 1` inside `M_{x'}(u) = a x' + e 1`. The
solution has `Y = Y_{x, M_{x'}}(u)` for the noise `u = (e 1, e 2)`.
