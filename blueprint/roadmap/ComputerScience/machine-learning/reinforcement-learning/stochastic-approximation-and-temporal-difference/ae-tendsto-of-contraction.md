# Tsitsiklis (1994), Theorem 3

On a probability space with a filtration `ℱ` indexed by
`ℕ`, for finitely many coordinates, let `x` follow the asynchronous update with nonfuture reads,
with every delayed index `τ i j t` tending to infinity almost surely (Assumption 1), with `x 0`,
`α`, `τ` and `w` measurable as in Assumption 2(a)-(c), noise satisfying Assumption 2(d)-(e) in
the form `IsCenteredNoise` with the envelope `A + B * M₁(t) ^ 2`, steps in `[0, 1]`,
Assumption 3 (divergent step sums, every squared-step partial sum at most the deterministic
`C`), Assumption 5 (positive weights `v`, `0 ≤ β < 1` and `‖F y - xstar‖_v ≤ β ‖y - xstar‖_v`
for every `y`) and a Borel iteration map. Then almost surely `x(t)` converges to `xstar`.
