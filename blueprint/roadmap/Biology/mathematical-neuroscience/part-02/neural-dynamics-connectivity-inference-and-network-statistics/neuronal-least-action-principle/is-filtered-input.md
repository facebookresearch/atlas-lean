# Is Filtered Input

Causal exponential filtering of an input encoded as a difference of measures. The closed
interval fixes the right-continuous convention at atoms. The input `(Measure.dirac s₀, 0)`
gives `exp (-(t - s₀) / tau) / tau` for `s₀ ≤ t`, and zero otherwise.
