# Interpolation Error

Let `f : ℝ → ℝ` be globally smooth (`ContDiff ℝ ∞ f`). Suppose every interpolation node
in `s` and the evaluation point `x` lie in `[a, b]`, and the derivative of order `s.card` is
bounded in absolute value by a nonnegative constant `C` on `[a, b]`. Then the absolute
Lagrange interpolation error at `x` is at most `C / s.card!` times the product of the distances
from `x` to the nodes in `s`.
