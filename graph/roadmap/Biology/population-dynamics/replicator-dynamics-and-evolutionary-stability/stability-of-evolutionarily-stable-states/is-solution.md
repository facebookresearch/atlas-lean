# Solution of replicator dynamics with migration

For an interaction matrix `W`, rewards
`r` and migration rates `μ t h k` from community `h` to community `k` at time `t`, a curve
`x : ℝ → A → H → ℝ` is a solution when, at every `t ≥ 0`, each entry `x t i h` is nonnegative,
the entries sum to `1`, and `s ↦ x s i h` has derivative `field W r (μ t) (x t) i h` at `t`.

## Sources

- A. Govaert, L. Zino and E. Tegling, IEEE Control Syst. Lett. 6 (2022) 2695–2700, numbering of arXiv:2203.00371v1 (the version read): Section II, equations (1), (3) and (6).
