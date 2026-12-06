# Edge sets realizable as one s-t trail (Lemma 1)

Let `V` be a finite node type, let
`s ≠ t` be nodes and let `W` be a finite set of ordered pairs `(u, v)` (edges from `u` to `v`) no
element of which has first coordinate `t`. Then some nonempty edge-list walk from `s` to `t`
lists every element of `W` exactly once and no other pair if and only if `W` satisfies the
balance condition (B) (excess `0` at every node other than `s` and `t`, `1` at `t` and `-1` at
`s`) and, for every node `v` of `W` whose mutual-reachability class `C = scc W.val v` is not
`{t}`, some element `(a, b)` of `W` has `a ∈ C` and `b ∉ C`.

## Sources

- F. H. C. Dias, L. Williams, B. Mumey and A. I. Tomescu, "Minimum flow decomposition in graphs with cycles using integer linear programming", arXiv:2209.00042 (2022), Lemma 1.
