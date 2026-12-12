# State Action Kernel

The matrix with entries `P^π((s, a), (s', a')) = P(s' | s, a) π(a' | s')` on state-action
pairs induced by the stationary stochastic policy `π` (AJKS Section 1.1.2). When
`M.Stochastic` holds, `stateActionKernel_mem` proves it is the transition matrix for the induced
chain.
