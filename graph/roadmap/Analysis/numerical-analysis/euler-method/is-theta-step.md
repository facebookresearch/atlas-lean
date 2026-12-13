# Is Theta Step

For an additive commutative monoid `E` with an ℝ-module structure and a field
`f : ℝ → E → E`, this relates `y` at time `t` to `yNext` at time `t + h`. The relation
allows any `θ` and `h`, without the classical bounds on `θ` or a forward mesh. It requires
`yNext = y + h • ((1 - θ) • f t y + θ • f (t + h) yNext)`.

## Sources

- E. Süli, *Numerical Solution of Ordinary Differential Equations*, §2.1, (16) for the scalar recurrence; the real-module relation with arbitrary `θ` and `h` is defined here.
