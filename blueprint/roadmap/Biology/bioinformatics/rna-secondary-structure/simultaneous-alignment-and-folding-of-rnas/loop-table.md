# Loop matrix

The dynamic programming matrix `M^{ab}` for the interiors of a pair of loops
closed by `a` and `b`, indexed by offsets `x = i - a.1` and `y = k - b.1`. Row and column `0` are
the all-gap boundary, `M(0, y) = y γ` and `M(x, 0) = x γ`. An inner entry is the maximum of the
deletion case `M(x - 1, y) + γ`, the insertion case `M(x, y - 1) + γ`, the base-match case
`M(x - 1, y - 1) + d` if `diag x y = some d`, and the base-pair-match cases `M(u, v) + d` for
`u < x`, `v < y` with `pg u v x y = some d`. In SPARSE, `u + 1` and `v + 1` are the offsets of the
left ends of the matched pairs whose right ends are at offsets `x` and `y`, and `d` scores the
matched pairs with their interiors.

## Sources

- S. Will, C. Otto, M. Miladi, M. Möhl and R. Backofen, "SPARSE: quadratic time simultaneous alignment and folding of RNAs without sequence-based heuristics", Bioinformatics 31(15) (2015), doi:10.1093/bioinformatics/btv185, Section 3.2 (the M-recursion of PARSE) and Section 3.3.1.
