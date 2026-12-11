# ESSS of the vaccination game with dynamic vaccine availability

When `k` influencers are
vaccinated, a vaccine-response `q` is an evolutionarily stable strategy against static mutations
at the state `x = (θ, ψ, η)` when `x` is an attractor of `field P q`
(`PrematureVaccineESS.IsAttractorOf`), the equilibrium response `q* = q(θ, ψ)` is the unique
static best response at `(θ, ψ)` (`bestResponses P C k θ ψ = {q*}`), and it stays so against
every static mutant: for every `p ∈ [0, 1]` there are states `y ε`, tending to `x` as `ε → 0⁺`,
such that for all small `ε > 0` the state `y ε` is an attractor of the field of the response
`(1 - ε) q + ε p` and `{q*}` is the static best-response set at its fractions. It is
`PrematureVaccineESS.IsESSASOf (field P) (bestResponses P C k) q x`.

## Sources

- V. Singh and V. Kavitha, "Stochastic vaccination game among influencers, leader and public", arXiv:2304.02380v2 (2023), Definition 1 (ESSS), with the combined response `ϖ_ε(q)` of Section 3 and the attractor `Υ*_ε` of Appendix A, Lemma 7. Not stated in the cited source: the choice of that attractor as one of a family of attractors tending to `x`.
