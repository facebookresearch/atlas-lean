# Beneficial Parent Prob

The probability that a child picks a beneficial parent when the individuals `i < k` are
beneficial, the others are wildtype, and parent `i` is chosen with probability proportional to
`W i` if beneficial and to `(1 - s) W i` if wildtype:
`(∑_{i < k} W_i) / (∑_{i < k} W_i + (1 - s) ∑_{i ≥ k} W_i)`. Real division returns `0` at a zero
denominator.
