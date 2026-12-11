# The reduced success probability

**The reduced success probability** `p_k = successProb K δ μ pK k` of a `k`-mutant in the
fitness-valley model, defined downwards from `p_K = pK` by the reduction of Weissman, Desai, Fisher
and Feldman (2009, Section IV.A, Eq. (8), and Appendix C): for `k < K`, `p_k` is the probability
`killingProb (1 - δ_k) 1 (μ_k p_{k+1}) 1` that the linear birth–death process with killing with
birth rate `1 - δ_k`, death rate `1` and killing rate `μ_k p_{k+1}`, started from one individual,
is ever killed; for `k ≥ K`, `successProb K δ μ pK k = pK`. In the source's reduction, each
`(k + 1)`-mutant that a `k`-mutant lineage produces is successful with probability `p_{k+1}`,
independently, so the lineage produces successful `(k + 1)`-mutants at rate `μ_k p_{k+1}` per
`k`-mutant, the births of unsuccessful ones leave the `k`-mutants unchanged, and a `k`-mutant is
successful when its lineage produces a successful `(k + 1)`-mutant, the killing here. That `p_k` is
then the probability that a `k`-mutant of the source's multitype branching process is successful
(some descendant is a `K`-mutant whose lineage establishes) is the source's claim, which this
definition takes as given rather than derives.
