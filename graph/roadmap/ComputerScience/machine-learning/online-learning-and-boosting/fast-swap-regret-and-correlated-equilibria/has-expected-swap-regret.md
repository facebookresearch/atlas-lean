# Has Expected Swap Regret

Expected normalized distributional swap regret against every adaptive adversary.
It holds exactly when `1 ≤ T`, the learner is measurable and, for every measurable adaptive
adversary with losses in `F` and every seed law of the adversary, the swap regret over the first
`T` rounds divided by `T` is integrable with expectation at most `ε`.
The existing `swapRegret` is cumulative, hence the explicit division by `T`.
