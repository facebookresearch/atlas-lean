# Number of type-`n` cells

For `n ≤ N`, `cellCount p N n ω t` is coordinate `n` at time
`t` of the path `JumpHold.path` with holding rate `EventJumpHold.holdRate (eventRate p N)`,
started at `initialState N` and driven by the steps `ω`; it is `0` for `n > N`.

## Sources

- M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Model (`Z_n(t)`, the number of cells of type `n` at time `t`).
