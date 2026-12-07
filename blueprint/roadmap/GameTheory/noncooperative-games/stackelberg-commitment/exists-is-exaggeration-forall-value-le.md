# Exaggeration is optimal for a convex–concave objective

If `O` is continuous on `[0, 1]`,
convex on `[0, m]` and concave on `[m, 1]`, then for a prior `p ∈ [0, 1]` some exaggerating policy
(state `true` always announced) has the largest value among all policies.

The proof shows that every policy is dominated by a split of the prior into the posteriors `0`
and some `t ≥ p`, which an exaggerating policy realizes, and maximizes over these.

## Sources

- E. Kamenica and M. Gentzkow, "Bayesian persuasion", Amer. Econ. Rev. 101 (2011), 2590–2615 (concavification); S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Theorem 3 and its proof in Appendix A.4 (when the objective is first strictly convex and then strictly concave in the belief, the optimal policy generates the posterior `0`, so `π(ι_S = h | ι = h) = 1`).
