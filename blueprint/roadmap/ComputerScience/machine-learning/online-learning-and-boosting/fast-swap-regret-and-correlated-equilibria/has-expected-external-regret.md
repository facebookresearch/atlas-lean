# Has Expected External Regret

Expected cumulative external regret against every adaptive adversary.
It holds exactly when the learner is measurable and, at every horizon `T`, for every measurable
adaptive adversary with losses in `F` and every seed law of the adversary, the external regret
over the first `T` rounds is integrable with expectation at most `R T`.
The product measure makes the two random seeds independent; measurability is
required so the outer expectation has its probabilistic meaning.
