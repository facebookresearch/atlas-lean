# Structure of the equilibrium objectives

Let `e` be the unilateral effort of the model,
`p ∈ [0, 1]` the prior of the high level and `π` a signaling policy, and consider equilibrium
selections `σ` (a Nash equilibrium of the public-goods game after each signal). Then:

1. the largest expected aggregate effort `𝔼_{ι, ι_S}[∑_k x_k]` over equilibrium selections is
   `α(G) 𝔼_{ι, ι_S}[e*]`, where `α(G)` is the independence number of `G`, and the specialized
   equilibrium in which a maximum independent set exerts `e*` after each signal attains it;
2. the smallest is `m(G) 𝔼_{ι, ι_S}[e*]`, where `m(G) = minAggregateEffort G` depends only on `G`,
   and every selection of distributed equilibria attains it;
3. if `G` has at least one vertex and some profile is tight at `1` (every closed-neighbourhood
   effort equal to `1`, as in a distributed equilibrium), the smallest expected probability that a
   random individual is safe is `𝔼_{ι, ι_S}[b(e*_{ι_S}; ι)]`.

## Sources

- S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Theorem 1, parts 1–3 (part 3 with the value attained by distributed equilibria), Lemma 1 and Lemma 2, and the proof of Theorem 1 in Appendix A.2.
