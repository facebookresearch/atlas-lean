# Lemma 8

**Lemma 8** (Tsitsiklis 1994, p. 196, eq. (25)), centered at `xstar` and with weights `v`.
For finitely many coordinates, let `x` follow the asynchronous update, with positive weights
`v`, `β ≥ 0` and `‖F y - xstar‖_v ≤ β ‖y - xstar‖_v` for every `y`, and with steps in `[0, 1]`
along the path `ω`. If `‖x(t₀) - xstar‖_v ≤ D` and every state read at a time `t₀ + n` lies
within `D` of `xstar` in `‖·‖_v`, then at every time `t₀ + n` each coordinate differs from
`xstar i` plus the noise restarted at `t₀` by at most `v i * Y(n)`, where
`Y(n) = β D + (1 - β) D ∏ s < n, (1 - α i (t₀ + s))` solves the recursion (24) from
`Y(0) = D`.
