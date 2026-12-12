# Conditional law of the next reshuffling order

Let `n ≥ 1`, let `f k : ℝ^d → ℝ` be
differentiable for each label `k : Fin n` (label `k + 1` in one-based notation), and fix a step
size `γ > 0`, an initial point `x₀` and a number `T` of epochs. In the random reshuffling run
`Cslib.MachineLearning.randomReshuffling f hf γ hγ x₀ T`, take the law of its order history
(the first component of its joint law). For every epoch `t < T` and every history of the
orders before `t` with positive probability, each order `σ` of the `n` labels is the order of
epoch `t` with conditional probability `1 / n!`, the joint mass of the history and `σ` divided
by the mass of the history.

## Remarks

Mishchenko, Khaled and Richtárik assume after equation (1) that each component is "differentiable and smooth". The fresh draw of each epoch's order in §1.1, Algorithm 1, does not use smoothness, so the statement assumes only the differentiability that defines the run.

## Sources

- K. Mishchenko, A. Khaled and P. Richtárik, *Random Reshuffling: Simple Analysis with Vast Improvements*, Advances in Neural Information Processing Systems 33 (2020), equation (1) and §1.1, p. 2, Algorithm 1. Mishchenko, Khaled and Richtárik assume after (1) that each component is "differentiable and smooth"; the fresh draw of each epoch's order in §1.1, Algorithm 1, does not use smoothness.
