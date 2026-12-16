# Dividing the untruncated factor by the selection probability is right only inside the selection event

**Dividing the untruncated factor by the selection probability is right only inside the
selection event.** Let `V` be a delay on a probability space `(Ω, P)` with law `μ` and
distribution function `F = cdf μ`, so that `F x = P(V ≤ x)`, strictly increasing on `[0, ∞)`, and
let an observation be included only because `V > v*`. For a lower bound `vL ≥ 0`, the untruncated
factor `1 - F vL` divided by `1 - F v*` is the conditional probability `P(V > vL | V > v*)` if and
only if `v* ≤ vL`, that is, if and only if the observed event `V > vL` lies inside the selection
event `V > v*`. For a range with `0 ≤ vL ≤ vU` and `v* < vU`, likewise,
`(F vU - F vL) / (1 - F v*)` is `P(vL < V ≤ vU | V > v*)` if and only if `v* ≤ vL`. For example,
if inclusion requires `V > 2`, the observation `V > 1` has conditional probability `1`, whereas
`(1 - F 1) / (1 - F 2) > 1`.

## Sources

- J. T. Wu, K. Leung, M. Bushman, et al., *Estimating clinical severity of COVID-19 from the transmission dynamics in Wuhan, China*, Nature Medicine 26 (2020), 506–510, Methods, likelihood of the serial intervals, which divides the untruncated factor `F(s_j^U | θ) - F(s_j^L | θ)` of each range by `1 - F(s_j^* | θ)`.
