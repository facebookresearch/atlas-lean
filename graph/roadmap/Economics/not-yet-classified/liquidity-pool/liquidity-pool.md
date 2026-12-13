# Liquidity Pool

A two-asset liquidity pool with states `S`, atomic actions `A`, transition `step` (τ),
admissibility `legal s w` of a sequence of actions (`w ∈ A_s` for the composite action), the payoff
`(dx, dy)` of an atomic action (π), the initial state `s₀` and the null action `⊥`. Composite
actions are lists, so composition is associative and payoffs add. For state-dependent payoffs,
use an atomic action that records its source and destination states. The payoff functions
`dx` and `dy` can then read those states from the action, and `legal` checks that the source
matches the current state.
