# The comorbidity-adjusted YLD of a cause never exceeds its unadjusted YLD

In a stratum
(a location, a year and an age-sex group) of population size `N > 0`, let the causes `k : κ` and
their severity levels `s : σ k` be finite types, so that the health states are the pairs
`⟨k, s⟩ : Σ k, σ k`, with disability weights `w k s ∈ [0, 1]`. Let an individual of the stratum
carry the random finite set `C ω` of health states, where `ω` follows a probability measure `μ`
and `C` is measurable. Its combined disability
`combinedDisability w' (C ω) = 1 - ∏ i ∈ C ω, (1 - w' i)`, where `w' ⟨k, s⟩ = w k s`, is
apportioned among its states in proportion to their weights,
`apportionedDisability w' (C ω) i = w' i * (combinedDisability w' (C ω) / ∑ j ∈ C ω, w' j)`, and
the comorbidity-adjusted YLD of cause `k` is `N` times the expected amount charged to its states,
`comorbidityAdjustedYLD μ N C w k = N * ∫ ω, A ω ∂μ`, where
`A ω = ∑ i ∈ C ω with i.1 = k, apportionedDisability w' (C ω) i`.
If each health state `⟨k, s⟩` of cause `k` has probability `P k s / N`, its prevalence `P k s` over
`N`, then

* `comorbidityAdjustedYLD μ N C w k ≤ yld (P k) (w k) = ∑ s, P k s * w k s`, the unadjusted YLD;
* equality holds exactly when, almost surely, no positive-weight state of cause `k` in `C`
  occurs together with another positive-weight state: every state `i ∈ C ω` of cause `k` with
  `w' i > 0` is the only state of `C ω` with positive weight.

No independence is needed: this holds for every joint law of the health states with these
probabilities for the states of cause `k`, among them the independent draws with which GBD 2021
Osteoarthritis Collaborators, The Lancet Rheumatology 5 (2023), e508–e522, simulate the health
states to compute comorbidity-adjusted YLDs (Methods; appendix, pp 7–8).
