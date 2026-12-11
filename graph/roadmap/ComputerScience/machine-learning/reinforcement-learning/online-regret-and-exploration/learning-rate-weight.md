# Weights defined by the learning rate of optimistic Q-learning

For a real `H` and natural numbers `t` and `i`, with `α_j = (H + 1) / (H + j)`,
`learningRateWeight H t i` is `α_t^0 = ∏_{j=1}^t (1 - α_j)` when `i = 0`, and
`α_t^i = α_i ∏_{j=i+1}^t (1 - α_j)` when `i ≥ 1`. An empty product is `1`, so `α_0^0 = 1`, and the
value is `α_i` when `1 ≤ i` and `t ≤ i`; `α_j = 0` when `H + j = 0`, as `x / 0 = 0`.

## Sources

- C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, "Is Q-learning Provably Efficient?", Advances in Neural Information Processing Systems 31 (NeurIPS 2018), the learning rate (3.1) and the weights (4.2), where `H` is the number of steps of an episode.
