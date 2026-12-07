# Evolutionarily stable strategy against static mutations in the premature-vaccine game

A response `q` is an ESS-AS at its limit state `x = (θ, ψ, η)` when `x` is an attractor of
`field P q` (`IsAttractor`), the equilibrium response `q* = q(θ, ψ)` is the unique static best
response at `(θ, ψ)` (`bestResponses P C θ ψ = {q*}`, which forces `q* ∈ [0, 1]`), and it stays
so against every static mutant: for every `p ∈ [0, 1]` there are states `y ε`, tending to `x`
as `ε → 0⁺`, such that for all small `ε > 0` the state `y ε` is an attractor of the population in
which a fraction `ε` of mutants vaccinates with probability `p` and the others follow `q`
(response `(1 - ε) q + ε p`), and `{q*}` is the static best-response set at its fractions.

## Sources

- V. Singh, K. Agarwal, Shubham and V. Kavitha, "Evolutionary vaccination games with premature vaccines to combat ongoing deadly pandemic", arXiv:2109.06008v1 (2021), Definition 1 (ESS-AS), with the mutant population `π_ε(β, q)` of Section 2, whose vaccination term `((1 - ε) q + ε p) φ ν` is that of Appendix C, Eq. (26), and whose attractor is the source's `Υ̂_ε` of Appendix C, Lemma 6 (p. 26), which, for `ρ > 1` and `q̃ ≠ 1` at `x`, makes it the unique attractor near `x`. Not stated in the cited source: the choice of that attractor as one of a family of attractors tending to `x`, which coincides with it where Lemma 6 applies.
