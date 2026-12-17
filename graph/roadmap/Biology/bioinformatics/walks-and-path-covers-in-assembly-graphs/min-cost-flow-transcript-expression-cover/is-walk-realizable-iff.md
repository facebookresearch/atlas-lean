# Edge multisets realizable as one s-t walk (Lemma 2)

Let `V` be a finite node type, let
`s ≠ t` be nodes and let `W` be a finite multiset of ordered pairs `(u, v)` (edges from `u` to
`v`). Then some nonempty edge-list walk from `s` to `t` traverses each `(u, v)` exactly
`W.count (u, v)` times if and only if `W` satisfies the balance condition (B) (excess `0` at every
node other than `s` and `t`, `1` at `t` and `-1` at `s`) and every node that is an end of an
element of `W` is reachable from `s` using only elements of `W`.

## Sources

- F. H. C. Dias, L. Williams, B. Mumey and A. I. Tomescu, "Minimum flow decomposition in graphs with cycles using integer linear programming", arXiv:2209.00042 (2022), Lemma 2.
