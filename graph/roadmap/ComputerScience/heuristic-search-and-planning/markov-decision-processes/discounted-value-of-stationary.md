# Stationary deterministic policies embed with their values

For a stochastic MDP with
finitely many states and actions and a discount `0 ≤ γ < 1`, the discounted value of the
history-dependent policy that plays `σ`, the series of discounted expected stage rewards under
its trajectory laws, is the value `policyValue` of `σ`, the fixed point of the Bellman operator
of `σ`, from every initial state.
