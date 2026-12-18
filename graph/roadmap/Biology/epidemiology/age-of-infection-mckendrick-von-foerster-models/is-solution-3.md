# Solution of the McKendrick–von Foerster equation along characteristics

`u` solves
`∂ₜ u + ∂ₐ u = f` along characteristics on `[0, T] × [0, ∞)`, with initial age profile `u₀` and
inflow `b` at age `0`:

* `u(0, a) = u₀(a)` for every `a ≥ 0`, and `u(t, 0) = b(t)` for every `0 < t ≤ T`;
* `f` is interval integrable along the characteristic segment from the boundary of the quadrant
  to each point `(t, a)` of `[0, T] × [0, ∞)`, that is, on `[t - min t a, t]`;
* for every `(t, a)` in `[0, T] × [0, ∞)` and every `0 ≤ h ≤ min t a`,
  `u(t, a) = u(t - h, a - h) + ∫_{t-h}^t f(s, a - t + s) ds`.

The balance term `f` may be built from `u`. Values at negative times or ages are not read.
