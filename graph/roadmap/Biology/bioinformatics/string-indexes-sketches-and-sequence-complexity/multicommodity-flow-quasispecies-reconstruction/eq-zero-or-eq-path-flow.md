# The commodities of a feasible solution are unsplittable

On a finite acyclic digraph `H`
with no arc into `s` and no arc out of `t`, every flow `g i` of a feasible solution of the
covering program is either `0` or the flow `pathFlow H P c` of a path `P` of `H` from `s` to `t`
with a value `0 < c ≤ 1`.

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm", Equations (2)–(8) (each flow `g^i` is unsplittable, along a simple `(s, t)`-path `P_i`).
