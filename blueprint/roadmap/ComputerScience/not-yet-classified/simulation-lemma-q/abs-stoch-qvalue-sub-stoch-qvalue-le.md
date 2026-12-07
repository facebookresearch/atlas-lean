# Model accuracy gives action-value accuracy

**Model accuracy gives action-value accuracy** (AJKS Lemmas 2.2 and 2.3, as in the proof of
Proposition 2.1): if `M` and `M'` have the same rewards, all in `[0, 1]`, and
`∑ s', |P(s, a, s') - P'(s, a, s')| ≤ ε` for all `s, a`, then for every stationary stochastic
policy `π`, state `s` and action `a`, `|Q^π_M(s, a) - Q^π_{M'}(s, a)| ≤ γ ε / (1 - γ)²`.
