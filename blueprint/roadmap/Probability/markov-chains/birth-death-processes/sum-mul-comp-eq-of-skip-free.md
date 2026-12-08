# One step of a finite chain along a level that moves by at most one

Let `P` be a real
matrix on a finite type `X` whose row at `x` adds up to `1`, and let `κ : X → ℕ` be a level that
the steps of nonzero weight from `x` change by at most one: `P(x, y) ≠ 0` implies
`κ y ≤ κ x + 1` and `κ x ≤ κ y + 1`. Then for every `f : ℕ → ℝ`,
`∑_y P(x, y) f(κ y) = f(κ x) + (f(κ x + 1) - f(κ x)) Z⁺(x) - (f(κ x) - f(κ x - 1)) Z⁻(x)`, where
`Z⁺(x) = ∑_{κ y = κ x + 1} P(x, y)` and `Z⁻(x) = ∑_{κ y + 1 = κ x} P(x, y)` are the total weights of
the steps that raise and lower the level.

## Sources

- derived here.
