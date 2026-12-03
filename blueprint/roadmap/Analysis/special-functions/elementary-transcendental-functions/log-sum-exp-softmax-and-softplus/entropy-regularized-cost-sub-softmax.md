# Entropy Regularized Cost sub softmax

At positive temperature `σ`, for real weights `p` of sum one, the cost gap from the softmax
is `σ * ∑ i, p i * log (p i / softmax (-c / σ) i)`. For nonnegative `p` the sum is its KL
divergence from the softmax, also on the boundary of the simplex.
