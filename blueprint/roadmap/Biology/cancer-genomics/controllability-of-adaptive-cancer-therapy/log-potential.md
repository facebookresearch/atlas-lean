# Logarithmic potential

`logPotential r = (1 + r) log (1 + r) + (1 - r) log (1 - r)` for
every real `r`, with Lean's real logarithm (`log 0 = 0` and `log x = log |x|`). The source's
`F_{1,log}` is this formula on `(-1, 1)`, `2 log 2` at `r = ±1`, and `+∞` outside `[-1, 1]`.

## Sources

- J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13, arXiv:2306.06389v1, Section 1, (1.9) (the potential `F_{1,log}`).
