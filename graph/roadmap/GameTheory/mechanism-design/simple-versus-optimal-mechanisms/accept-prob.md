# Tail mass at a posted price

`acceptProb μ p = μ.real [p, ∞)`, the real-valued mass of the
values at least `p` (ties accept). For a probability law `μ` it is the probability that a value
drawn from `μ` accepts the price `p`. For an arbitrary measure it is a nonnegative real that may
exceed `1`, and it is `0` when `μ [p, ∞) = ∞`, by the convention of `Measure.real`.
