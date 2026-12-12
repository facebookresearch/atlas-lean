# An observed zero is a dropout with probability strictly between zero and one

For `φ > 0`
and `μ > 0`, the conditional probability that an observed zero comes from a dropout of a positive
count, `∑_{x ≥ 1} σ(γ₀ + γ₁ x) f_NB(x; μ, φ) / P(Y = 0)`, lies in the open interval `(0, 1)`: an
observed zero can be either a biological zero or a dropout.
