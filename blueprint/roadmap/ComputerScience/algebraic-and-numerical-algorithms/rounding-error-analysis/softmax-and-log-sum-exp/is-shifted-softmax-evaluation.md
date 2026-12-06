# Is Shifted Softmax Evaluation

The two-pass shifted softmax evaluation with separate relative errors for
subtractions, exponentials, sequential additions, the denominator, and divisions.
The order contains every index except `k` exactly once. The exponential at `k`
is rounded too, while the denominator uses the literal `1`.
