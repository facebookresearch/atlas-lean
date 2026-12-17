# Dudley Discrete RHS

Normalized discrete Dudley right-hand side: `2 ^ (1 - N)` plus
`(6 / √n)` times the chaining sum `∑_{i=1}^{N-1} 2 ^ -i * √(log N(2 ^ -i))`,
indexed by `j = i - 1` over `Finset.range (N - 1)`. At `N = 1` the sum is empty
and the value is one.
