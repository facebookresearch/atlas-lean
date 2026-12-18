# Compute a first-hit path reward from its step rewards

In a state-reward MDP `M`
with countable states and finite actions, suppose `r i` is the reward at the source of
step `i` for a fixed action `a`. Rewards are independent of the action, so the cumulative
reward of `p` is the sum of `r i` over its steps, omitting the final state.
