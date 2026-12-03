# The expected combined disability under independent draws across causes

In a stratum
(a location, a year and an age-sex group) of population size `N`, let the causes `k : κ` and their
severity levels `s : σ k` be finite types, so that the health states are the pairs
`⟨k, s⟩ : Σ k, σ k`, with disability weights `w k s ≥ 0` and prevalences `P k s`. Let an
individual carry the random finite set `C ω` of health states, where `ω` follows a probability
measure `μ` and `C` is measurable, and suppose that

* each state `⟨k, s⟩` has probability `P k s / N`;
* the parts `{i ∈ C ω | i.1 = k}` of `C` belonging to the different causes `k` are mutually
  independent;
* almost surely an individual has at most one severity level of each cause: two states of `C ω`
  of the same cause are equal.

The individual's combined disability is `combinedDisability w' (C ω) = 1 - ∏ i ∈ C ω, (1 - w' i)`,
where `w' ⟨k, s⟩ = w k s`. It is apportioned among the states of `C ω` in proportion to their
weights, `apportionedDisability w' (C ω) i = w' i * (combinedDisability w' (C ω) / ∑ j ∈ C ω, w' j)`
(`0` when the sum is `0`, by `x / 0 = 0`), and the comorbidity-adjusted YLD of cause `k` is `N`
times the expected amount charged to its states,
`comorbidityAdjustedYLD μ N C w k = N * ∫ ω, A ω ∂μ`, where
`A ω = ∑ i ∈ C ω with i.1 = k, apportionedDisability w' (C ω) i`. With
`yld (P k) (w k) = ∑ s, P k s * w k s` the unadjusted YLD of cause `k`,

* the expected combined disability is
  `∫ ω, combinedDisability w' (C ω) ∂μ = 1 - ∏ k, (1 - yld (P k) (w k) / N)`;
* the comorbidity-adjusted YLDs of all causes sum to `N` times it:
  `∑ k, comorbidityAdjustedYLD μ N C w k = N * (1 - ∏ k, (1 - yld (P k) (w k) / N))`.

With one severity level per cause, the parts are the presences of the single states, drawn
independently. GBD 2021 Osteoarthritis Collaborators, The Lancet Rheumatology 5 (2023), e508–e522,
simulate the health states assuming independence to compute comorbidity-adjusted YLDs (Methods;
appendix, pp 7–8); these two identities are elementary consequences of that model, which the
source does not state.
