# Finite log-entropy (3.3)

A function `v` on `Ω` satisfies the source's condition (3.3),
`0 ≤ v ≤ 1` and `∫_Ω (|ln v| + |ln (1 − v)|) dx < ∞`, written here as: `v` is almost everywhere
measurable on `Ω`, `0 < v < 1` almost everywhere on `Ω`, and `|ln v| + |ln (1 − v)|` is integrable
on `Ω`. For a measurable `v` with `0 ≤ v ≤ 1`, the extended logarithm (`ln 0 = −∞`) makes the
finite integral force `v ≠ 0` and `v ≠ 1` almost everywhere, so the two forms agree; the strict
bounds are written out because Lean's `Real.log 0 = 0`.

## Sources

- M. Chugunova, H. Ji, R. Taranets, N. Vasylyeva, *Analysis of a radiotherapy model for brain tumors*, arXiv:2409.17903v1 (2024), (3.3) and (3.4).
