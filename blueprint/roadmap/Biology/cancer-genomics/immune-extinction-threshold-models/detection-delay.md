# Detection delay

For a path `C` and a time `t₀`,
`detectionDelay C t₀ ω = inf {s - t₀ : s > t₀, C s ω ≥ 1}` in `[0, ∞]`, and `∞` when the path
never reaches `1` after `t₀`.

## Sources

- P. Shrestha, Y. Fan and J. T. George, "Coupled SDE-ODE modeling of tumor-immune dynamics to infer biomarker release", Bulletin of Mathematical Biology (2026), <https://doi.org/10.1007/s11538-026-01665-9>, Lemma 6 (the stopping time `τ` and `τ - t`).
