# Root recurrence for optimal orderings

For an ordering `σ₀ = (σ_{0,1}, …, σ_{0,d})` of the
children of the root and a sampling time `H`, the supremum over the children's birth times
`0 = t_0 ≤ t_{σ_{0,1}} ≤ ⋯ ≤ t_{σ_{0,d}} ≤ H` of the root's factor
`cloneFactor (θ 0) t H 0 σ₀` times the optimal likelihoods `optimalLikelihood T θ k (H - t_k)` of
the subtrees of the children `k`, each with the remaining horizon `H - t_k`. It is the whole
`σ₀`-term of the exact multiplicative recurrence of Lemma 1 (Eq. 6) stated in
`WantedExt.Biology.CancerGenomics.StableMutationOrderingsWanted.stable_optimal_orderings`, where
the optimal likelihood of the tree is the maximum of these terms over `σ₀`; the source writes that
recurrence for log-likelihoods, with times rescaled by `H`, up to `≈`.

## Sources

- Tsyvina et al. (2020), PMC7728263, Section 2.2, Lemma 1 (Eq. 6), and Section 2.3, Eqs. 7–9.
