# Generator of the competitive Lotka–Volterra diffusion

**Generator of the competitive Lotka–Volterra diffusion** (Czuppon and Traulsen 2018,
Eq. (5), with common birth rate `β` and death rate `γ`). For a test function
`f : ℝ × ℝ → ℝ` and a point `q = (x, y)`, with `∂ₓ` and `∂_y` the partial derivatives
(`deriv` of the restrictions of `f` to the horizontal and vertical lines through `q`) and
Lean's convention `t / 0 = 0`,

`G f (x, y) = x (β - γ - x / a - y / b) ∂ₓ f + y (β - γ - x / c - y / d) ∂_y f`
`    + x / (2 M) (β + γ + x / a + y / b) ∂ₓ² f + y / (2 M) (β + γ + x / c + y / d) ∂_y² f`.

Here `x` and `y` are the numbers of mutant (`X`) and resident (`Y`) individuals divided by
the system size `M`. Each individual gives birth to an offspring of its own type at per-capita
rate `β` and dies at per-capita rate `γ`; an `X` individual also dies from competition at
per-capita rate `x / a + y / b` and a `Y` individual at rate `x / c + y / d`. Time is in the
units of the rates, and `M` is the source's system size, not the number `2N` of gene copies of
`Domains/Biology/README.md`.
