# Attractor of a vector field on the states of a vaccination game

For a vector field
`F` on the states `x = (θ, ψ, η)` (`x 0, x 1, x 2`), the state `x` is an attractor when it lies in
the state region (`θ, ψ ≥ 0`, `θ + ψ ≤ 1`, `η > 0`), satisfies `F x = 0`, and is locally
asymptotically stable in the sense of Lyapunov for the forward solutions of `x' = F x` that start
in the state region: for every `ε > 0` there is `δ > 0` such that every such solution `γ` (a path
with a two-sided derivative `F (γ t)` at every `t ≥ 0`) with `dist (γ 0) x < δ` stays within `ε`
of `x` for `t ≥ 0`, and there is `δ > 0` such that every such solution with `dist (γ 0) x < δ`
tends to `x`. Distances are those of the maximum norm. The notion quantifies over the solutions
that exist; it does not assert that solutions exist.

## Sources

- V. Singh, K. Agarwal, Shubham and V. Kavitha, "Evolutionary vaccination games with premature vaccines to combat ongoing deadly pandemic", arXiv:2109.06008v1 (2021), Section 4 (the attractors of ODE (11), "locally asymptotically stable in the sense of Lyapunov"); V. Singh and V. Kavitha, "Stochastic vaccination game among influencers, leader and public", arXiv:2304.02380v2 (2023), Section 3 (the attractors of its ODE (2), "locally asymptotically stable equilibria in Lyapunov sense"). Standard; not stated in the cited sources: the maximum norm. Not stated in the cited sources: the restriction to the solutions that start in the state region.
