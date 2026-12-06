# Discrete Dynkin martingale for a bounded observable

Let `X` be a Markov chain
with kernel `κ` relative to `ℱ`, and let `f` be a bounded measurable real observable.
Write `Kf(x) = ∫ y, f y ∂(κ x)`. Then the process
`Mₙ = f(Xₙ) - f(X₀) - ∑ k < n, (Kf(Xₖ) - f(Xₖ))` is a martingale for `ℱ`.

The process is adapted, and each `Mₙ` is integrable by measurability, boundedness
of `f` and `Kf`, and finiteness of the sum. Its increment `f(Xₙ₊₁) - Kf(Xₙ)` has conditional
mean zero by the one-step function form of Chapman–Kolmogorov. Apply the
martingale criterion for zero conditional increments.

## Sources

- R. Durrett, *Probability: Theory and Examples*, fifth edition, 2019, §5.2, Theorem 5.2.3 (the one-step conditional expectation); the compensation calculation is given above.
