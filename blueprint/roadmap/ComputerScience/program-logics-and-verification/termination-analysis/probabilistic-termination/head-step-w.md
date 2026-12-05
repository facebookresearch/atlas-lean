# One-step probabilistic head reduction

If the closed ground term `t` has head
`F t₁ ⋯ tₖ`, rewrite it to the substitution instance of `tL` (for `true`, the `L` choice)
with weight `p` or of `tR` (for `false`, the `R` choice) with weight `1 - p`. Terms headed
by `e` or `Ω` do not reduce.
