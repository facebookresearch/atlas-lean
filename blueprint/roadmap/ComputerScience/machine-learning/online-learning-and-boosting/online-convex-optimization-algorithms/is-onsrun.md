# Is ONSRun

An Online Newton Step run over `K` with step parameter `γ`, initial
precision `ε`, supplied directions `g` and plays `x`: the algebraic update
for supplied directions, with no positivity hypotheses. Round `0` plays the
initial point in `K`, and each round `t + 1` plays a generalized projection
onto `K`, for the quadratic objective of the post-update Gram matrix
`ε • 1 + ∑ s < t + 1, g s * (g s)ᵀ` (which includes the round-`t` direction),
of the Newton step `x t - γ⁻¹ • A⁻¹ * g t`. With zero initial precision
and every supplied direction zero, the quadratic objective is identically
zero, so every sequence inside the feasible set satisfies the predicate
for any step. For convex sets and positive parameters the matrices are
positive definite and it is Algorithm 12 of the book.
