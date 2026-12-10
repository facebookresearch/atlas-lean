# Revenue le extended virtual surplus

For independent marginals `μ i` each satisfying `IsRegular (μ i)` and any mechanism `M`
satisfying `M.IsBayesOptimalCandidate μ` (ex-post feasibility, integrable real own-report slices
and coordinate payments, all-real-report BIC, and marginal-a.e. interim IR) with jointly
measurable allocations `∀ i, Measurable fun t => M.alloc t i`, `M.revenue μ` is at most `∑ i,
revenueCurve (μ i) 0 + ∫ x in Ioi 0, (1 - ∏ i, (1 - (virtualLaw (revenueCurve (μ i))).real (Ici
x)))`.
