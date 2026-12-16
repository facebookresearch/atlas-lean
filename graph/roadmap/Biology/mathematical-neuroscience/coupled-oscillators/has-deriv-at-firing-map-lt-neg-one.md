# The firing map expands

Let `f` and `g` satisfy `StateFunction f g`: `f` is smooth on
`[0, 1]`, with `f(0) = 0`, `f(1) = 1`, `f' > 0` and `f'' < 0` on `[0, 1]` (one-sided derivatives at
the endpoints), and `g` maps `[0, 1]` to `[0, 1]` and is the inverse of `f` there. Let `ε > 0` and
`0 < φ < 1`, and assume no absorption, `f(1 - φ) + ε < 1`. Then the firing map
`h = firingMap f g ε` has a derivative `d` at `φ` with `d < -1`.

## Sources

- R. E. Mirollo and S. H. Strogatz, "Synchronization of pulse-coupled biological oscillators", SIAM J. Appl. Math. 50 (1990) 1645–1662.
