# Randomized Single Threshold Reward

The reward from the first observation strictly above `τ`, or equal to `τ` with its
coin showing `true`, and zero if none is accepted. Rejected observations are replaced by
`τ - 1`, which is strictly below the acceptance cutoff.
