# Expected Cost

The expected total incentive cost when the initial cooperator count is equally likely to be
`1` or `N - 1`: `E = θ ∑ᵢ (F 1 i + F (N - 1) i) / 2 · wᵢ`, summed over the transient states
`i = 1, …, N - 1` with `F = fundamentalMatrix N β δ θ`, where `wᵢ = i` for reward
(`reward = true`, paying each cooperator) and `wᵢ = N - i` for punishment (`reward = false`,
paying to punish each defector). The value for `N < 2` is an auxiliary extension by zero.
