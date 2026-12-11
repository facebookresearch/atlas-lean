# Weighted paths solve the covering program

For paths `P i` of `H` from `s` to `t` and
weights `c i ∈ [0, 1]`, `i : Fin k`, such that every arc `e` gets total weight
`∑ i, pathFlow H (P i) (c i) e` at least its demand `d e`, the path flows
`pathFlow H (P i) (c i)` with the indicators `pathFlow H (P i) 1` are a feasible solution.

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm", Problem 1 and Equations (2)–(7).
