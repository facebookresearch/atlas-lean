# Anc

The ancestor relation `i ≺_{S_c} j` of the state tree `S_c`: `i ≺_{S_c} j` iff
`i = up_c^n(j)` for some `n ≥ 0`, where `up_c = up c` is the parent map of `S_c` with
`up_c(0) = 0` and `up_c^n` is its `n`-fold iterate, `up_c^0(j) = j`. That is, `i` lies on the
path from the root state `0` to `j` in `S_c`, `i = j` included.

## Sources

- arXiv:1604.02605, Section 3.3.
