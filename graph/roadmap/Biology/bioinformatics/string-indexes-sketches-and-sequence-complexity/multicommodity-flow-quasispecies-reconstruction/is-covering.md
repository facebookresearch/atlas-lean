# Feasible solution of the covering program

Flows `g i` and indicators `f i`, `i : Fin k`,
on the arcs of `H` satisfy the constraints of the program: every arc `e` gets total flow
`∑ i, g i e` at least its demand `d e` (2); each flow `g i` is conserved at every vertex other
than `s` and `t` (3); the indicators of each commodity add up to at most `1` over the arcs out of
every vertex (4); `g i e ≤ f i e` (5); `f i e ∈ {0, 1}` (6); and `g i e ∈ [0, 1]` (7).

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm", Equations (2)–(7).
