# Permuted Pass spec

In DNA reads `S` at odd order $2n+1$, let `a` be a side of an observed vertex. Fold any
permutation of all occurrence records from the unvisited table. There are at most four real
edges at `a`. The resulting side state is `single b` iff its only real edge extends by `b` and
it has no placeholder; it is `multi` iff it has a placeholder or at least two real edges. The
lookup in the same table reports true iff the graph's flanking conditions hold at `a`.
Derived here by combining the graph and DFA results for Khan and Patro (2021), §§4.2–4.7.
