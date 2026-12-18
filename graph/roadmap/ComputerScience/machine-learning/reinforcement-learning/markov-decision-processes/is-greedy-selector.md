# Stationary selector attaining the undiscounted one-step maximum

For finite states and finite nonempty actions, for each current state
`s`, `σ s` maximizes `r s a + ∑ s', P (s' | s, a) * v s'` over all
actions `a`, without discount, where the sum ranges over next states
`s'`. Here `r` is the raw real state-action reward and `P (s' | s, a)`
is the raw real transition weight from `s` under `a` to `s'`; when
`M.Stochastic` holds, these weights give the transition probabilities.
