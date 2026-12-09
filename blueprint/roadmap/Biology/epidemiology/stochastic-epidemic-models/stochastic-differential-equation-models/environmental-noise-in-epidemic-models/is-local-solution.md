# Is Local Solution

`X` is a continuous strong local solution on `[0, τ)` of `dX = b(X) dt + g(X) dB`
with `X 0 = x₀`, specified by stopped Itô equations. `τ` is a stopping time and, almost surely,
`0 < τ`, `X 0 = x₀` and `X` is continuous on `[0, τ)`. There are finite stopping times `θ n`
that almost surely increase to `τ` and stay below it, such that each stopped process
`X^{θ n}` is progressive and almost surely continuous and, for every coordinate `j` and every
`t`, the stopped diffusion (`g (X u) j` for `u ≤ θ n`, `0` after) is square integrable and
Itô-approximable on `[0, t]`, `u ↦ b (X u) j` is almost surely interval integrable on
`[0, t ∧ θ n]`, and almost surely
`X (t ∧ θ n) j = x₀ j + ∫_0^{t ∧ θ n} b (X u) j du + ∫_0^t (stopped diffusion) dB`, the last
integral being the repository's `L²` Itô integral `itoIntegral`. Values of `X` at and after
`τ` have no role.
