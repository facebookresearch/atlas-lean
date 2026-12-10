# Feasibility of the reachability constraints (Lemma 3)

Let `V` be a finite node type, let
`E` be a finite set of ordered pairs (edges) such that no edge of `E` ends at `s`, let `t` be a
node and let `W` be a finite multiset of elements of `E`. Then the reachability constraints
`IsReachILP E s t x d y` with traversal counts `x (u, v) = W.count (u, v)` have a solution in node
labels `d` and selectors `y` if and only if `W` is empty, or `W` satisfies the balance condition
(B) for `s` and `t` and every node that is an end of an element of `W` is reachable from `s`
using only elements of `W`.

## Sources

- F. H. C. Dias, L. Williams, B. Mumey and A. I. Tomescu, "Minimum flow decomposition in graphs with cycles using integer linear programming", arXiv:2209.00042 (2022), Lemma 3.
