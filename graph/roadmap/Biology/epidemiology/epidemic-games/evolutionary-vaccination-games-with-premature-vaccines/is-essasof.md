# ESS-AS for a family of vector fields and a best-response map

Let `F q` be the vector field
on the states `x = (θ, ψ, η)` induced by a response `q : ℝ → ℝ → ℝ` and `B θ ψ` the set of static
best responses at the infected and vaccinated fractions `θ` and `ψ`. A response `q` is an ESS-AS
at the state `x` when `x` is an attractor of `F q` (`IsAttractorOf`), the equilibrium response
`q* = q(θ, ψ)` is the unique static best response at `(θ, ψ)` (`B θ ψ = {q*}`), and it stays so
against every static mutant: for every `p ∈ [0, 1]` there are states `y ε`, tending to `x` as
`ε → 0⁺`, such that for all small `ε > 0` the state `y ε` is an attractor of `F` at the response
`(1 - ε) q + ε p` (`mixResponse`), and `{q*}` is the static best-response set at its fractions.

## Sources

- V. Singh, K. Agarwal, Shubham and V. Kavitha, "Evolutionary vaccination games with premature vaccines to combat ongoing deadly pandemic", arXiv:2109.06008v1 (2021), Definition 1 (ESS-AS) with the mutant population `π_ε(β, q)` of Section 2 and the attractor `Υ̂_ε` of Appendix C, Lemma 6; V. Singh and V. Kavitha, "Stochastic vaccination game among influencers, leader and public", arXiv:2304.02380v2 (2023), Definition 1 (ESSS), with the combined response `ϖ_ε(q)` of Section 3 and the attractor `Υ*_ε` of Appendix A, Lemma 7. Not stated in the cited sources: the choice of that attractor as one of a family of attractors tending to `x`.
