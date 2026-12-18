# Average-reward Bellman optimality equation

For finite states and finite nonempty actions, for each current state
`s`, `ρ + v s` equals the maximum over actions `a` of
`r s a + ∑ s', P (s' | s, a) * v s'`. Here `r s a` is the raw real
state-action reward and `P (s' | s, a)` is the raw real transition
weight from `s` under `a` to `s'`; when `M.Stochastic` holds, these
weights give the transition probabilities. The dummy index `s'` is
bound inside the sum.
