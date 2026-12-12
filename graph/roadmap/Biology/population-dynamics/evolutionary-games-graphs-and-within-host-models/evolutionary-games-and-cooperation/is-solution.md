# Solution of the replicator dynamics with strategy-dependent time delays

For payoffs
`a, b, c, d`, delays `τ_C, τ_D` and a history `(φ_x, φ_p)`, with `τ_M = max τ_C τ_D`,
`IsSolution a b c d τC τD φx φp x p` says that the frequency `x` of `C` and the population size
`p` satisfy: `x = φ_x` and `p = φ_p` on `[-τ_M, 0]`; `x` and `p` are continuous on `[-τ_M, ∞)`;
`p(t) ≠ 0` for `t ≥ 0`; and at every `t ≥ 0` the right derivatives are
`x'(t) = (x(t - τ_C) p(t - τ_C) U_C(x(t - τ_C)) (1 - x(t))`
`  - (1 - x(t - τ_D)) p(t - τ_D) U_D(x(t - τ_D)) x(t)) / p(t)` and
`p'(t) = -p(t) + x(t - τ_C) p(t - τ_C) U_C(x(t - τ_C))`
`  + (1 - x(t - τ_D)) p(t - τ_D) U_D(x(t - τ_D))`,
with `U_C(y) = a y + b (1 - y)` and `U_D(y) = c y + d (1 - y)`. No sign is imposed on the
history; the intended delays are `τ_C, τ_D ≥ 0`.

## Sources

- J. Miękisz and M. Bodnar, arXiv:2102.03823 (2021), Section II.A, equations (5), (7) and (8).
