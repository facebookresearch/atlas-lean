# Singular resistance level

**Singular resistance level** (Satouri, Rezaei and Staňková 2025, equation (10)). The
resistance strategy

`u_R*(m) = -k / b + (-m g + √(m² g² + 4 m g d b)) / (2 b d g)`.

For `g, d, b > 0`, `k ≥ 1` and `m ≥ 0`, `Ξ(u, m) = -g d - g m / (k + b u) + b m / (k + b u)²` has
the sign of `u_R*(m) - u` for every `u ≥ 0` (Lemma 1 of the source). The formula is evaluated at
all real parameters, with Lean's conventions `x / 0 = 0` and `√x = 0` for `x < 0`, which apply
only outside that range.
