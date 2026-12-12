# Tsitsiklis (1994), Theorem 2

On a probability space with a filtration `ℱ` indexed by
`ℕ`, for finitely many coordinates, let `x` follow the asynchronous update with nonfuture reads,
with every delayed index `τ i j t` tending to infinity almost surely (Assumption 1), with `x 0`,
`α`, `τ` and `w` measurable as in Assumption 2(a)-(c), noise satisfying Assumption 2(d)-(e) in
the form `IsCenteredNoise` with the envelope `A + B * M₁(t) ^ 2`, steps in `[0, 1]`,
Assumption 3 (divergent step sums, every squared-step partial sum at most the deterministic
`C`) and Assumption 4 (`F` monotone and continuous, `xstar` its unique fixed point, and
`F x - r ≤ F (x - r) ≤ F (x + r) ≤ F x + r` for every `x` and `r > 0`). If the iterates are
bounded almost surely, then almost surely `x(t)` converges to `xstar`.
