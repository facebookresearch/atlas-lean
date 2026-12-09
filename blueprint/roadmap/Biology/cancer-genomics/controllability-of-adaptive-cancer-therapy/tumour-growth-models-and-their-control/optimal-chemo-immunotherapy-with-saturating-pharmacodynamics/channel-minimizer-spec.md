# Channel minimizer properties

For exposure weight `a`, switching potential `φ` and
dose bound `m`, with `w = Real.saturatingArgmin a φ m` and `f = channelObjective a φ`, the
conjunction of: `w ∈ [0, m]`; `w` minimizes `f` on `[0, m]`; `w = 0` if `φ ≥ -a`; if
`-a (1 + m)² < φ < -a`, then `w = -1 + √(-φ / a)`, `w ∈ (0, m)`, `f` has derivative `0` at
`w`, the second derivative of `f` at `w` is positive, `w` is a local minimizer of `f` on
`[0, m]`, and every local minimizer of `f` on `[0, m]` equals `w`; `w = m` if
`φ ≤ -a (1 + m)²`; and, at every `q ∈ [0, m]`, `f` has derivative `a + φ / (1 + q)²` and
the derivative of `f` has derivative `-2 φ / (1 + q)³`.

## Sources

- Kidane, Motayed and Wang (2026), "Optimal chemo–immunotherapy scheduling", Discrete and Continuous Dynamical Systems - B 38, 280–302; arXiv:2609.11213, Proposition 1 and its proof.
