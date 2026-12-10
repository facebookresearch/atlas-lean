# Optimal likelihood of a subtree

For rates `θ`, a node `k` and a horizon `h`, the
supremum of `subtreeLikelihood T σ θ t h k` over the birth orderings `σ` of `T` and the times `t`
feasible for the subtree of `k` (`IsFeasibleFrom`). For `k = 0`, positive rates and `H > 0`,
`log (optimalLikelihood T θ 0 H)` is the source's `L_{T,θ}(H) = max_{σ,t} L(T | θ, t, H, σ)`.
At `H = 0` every feasible time is `0`, so `optimalLikelihood T θ 0 0 = 0` when the tree has an
edge, and its logarithm is `Real.log 0 = 0` rather than `-∞`. For `h ≥ 0` and positive rates the
set is nonempty and bounded above
(`nonempty_optimalLikelihood_set`, `bddAbove_optimalLikelihood_set`); for `h < 0` no times are
feasible and the value is `sSup ∅ = 0`.

## Sources

- Tsyvina et al. (2020), PMC7728263, Section 2.2, Eq. 5.
