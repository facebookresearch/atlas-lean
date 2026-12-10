# One commodity is a single path flow

Let `H` be a finite acyclic digraph with no arc into
`s` and no arc out of `t`. A flow `x` that is conserved at every vertex other than `s` and `t`,
has values in `[0, 1]`, and lies below indicators `y` with values in `{0, 1}` whose sum over the
arcs out of every vertex is at most `1`, is either `0` or the flow `pathFlow H P c` of a path `P`
of `H` from `s` to `t` with a value `0 < c ≤ 1`.

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm", Equations (3)–(8) (the constraints (4) make each flow unsplittable, along a simple `(s, t)`-path, with equal values on its edges).
