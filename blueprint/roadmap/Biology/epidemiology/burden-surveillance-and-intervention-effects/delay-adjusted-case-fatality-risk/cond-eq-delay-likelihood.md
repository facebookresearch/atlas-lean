# The censored and truncated likelihood of delays is the exact likelihood

For finite index
types `A` and `B`, let `V j`, `j : A ⊕ B`, be independent delays on a probability space `(Ω, P)`,
each with law `μ`, where `μ` has the measurable density `f θ ≥ 0` with respect to Lebesgue measure
and `F θ` is its distribution function `cdf μ`, so that `F θ x = P(V j ≤ x)`. The factor of each
observation is the probability, or for an exact value the density, of the observed event
conditional on the selection event:

1. for every truncation point `v*` and lower bound `vL`, `P(V j > vL | V j > v*)` is the factor
   `(1 - F θ (max vL v*)) / (1 - F θ v*)` of `rightCensored vL`;
2. for every range with `vL ≤ vU` and `v* < vU`, `P(vL < V j ≤ vU | V j > v*)` is the factor
   `(F θ vU - F θ (max vL v*)) / (1 - F θ v*)` of `intervalCensored vL vU`;
3. the law of `V j` conditional on `V j > v*` has the density that is the factor
   `f θ x / (1 - F θ v*)` of `exact x` at every `x > v*`, and `0` at every `x ≤ v*`;
4. if `f θ` vanishes on `(-∞, 0)`, so that the delays lie in `[0, ∞)`, then `F θ` vanishes on
   `(-∞, 0]`, so that `1 - F θ 0 = 1`, and conditioning on `V j > 0` leaves `P` as it is: the
   truncation point `0` imposes no truncation;
5. for truncation points `vstar : A ⊕ B → ℝ`, lower bounds or ranges `c b` of the delays `b : B`,
   each range `intervalCensored vL vU` with `vL ≤ vU` and `vstar (inr b) < vU`, and every
   measurable set `E` of values `v : A → ℝ` of the other delays, the probability that
   `(V (inl a))_a ∈ E` and that every `V (inr b)` lies in the event that `c b` records
   (`V (inr b) > vL` or `vL < V (inr b) ≤ vU`), conditional on `V j > vstar j` for every `j`, is
   the integral over `E ∩ {v | ∀ a, vstar (inl a) < v a}`, against Lebesgue measure, of the
   likelihood `delayLikelihood f F obs vstar θ` of the exact values `obs (inl a) = exact (v a)` and
   the censored observations `obs (inr b) = c b`.

So the likelihood, as a function of the exactly observed values, is the density of the data
conditional on every observation being selected, the exact likelihood of independent censored and
truncated observations. With `x / 0 = 0`, items 1, 2, 3 and 5 hold also when a selection event
has probability `0`, both sides being `0`.

## Sources

- J. T. Wu, K. Leung, M. Bushman, et al., *Estimating clinical severity of COVID-19 from the transmission dynamics in Wuhan, China*, Nature Medicine 26 (2020), 506–510, Methods, likelihoods of the onset-to-death delays and of the serial intervals, products of such factors, where the factor of a range is written with `F(s_j^L | θ)`, the factor here when `s_j^L ≥ s_j^*`.
