# Uncertain SIRD model under linear feedback

For rate sequences `δ v d : ℕ → ℝ`, a gain
`K` and initial counts `S₀`, `I₀`, `trajectory δ v d K S₀ I₀ k` is the state on day `k` started
from `(S₀, I₀, 0, 0)` on day `0`, where day `k` applies `step (δ k) (v k) (d k) (K * I)` to the
state of that day, `I` being its infected count.

## Sources

- C.-H. Hsieh, "On control of epidemics with application to COVID-19", arXiv:2011.00790 (2020), Section 2.1, Eq. (1), and Section 3.6. https://doi.org/10.48550/arXiv.2011.00790
