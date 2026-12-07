# Downplaying is optimal for a concave–convex objective

If `O` is continuous on `[0, 1]`,
concave on `[0, m]` and convex on `[m, 1]`, then for a prior `p ∈ [0, 1]` some downplaying policy
(state `false` always announced) has the largest value among all policies.

## Sources

- E. Kamenica and M. Gentzkow, "Bayesian persuasion", Amer. Econ. Rev. 101 (2011), 2590–2615 (concavification); S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Theorem 3 and its proof in Appendix A.4 (when the objective is first strictly concave and then strictly convex in the belief, the optimal policy generates the posterior `1`, so `π(ι_S = l | ι = l) = 1`).
