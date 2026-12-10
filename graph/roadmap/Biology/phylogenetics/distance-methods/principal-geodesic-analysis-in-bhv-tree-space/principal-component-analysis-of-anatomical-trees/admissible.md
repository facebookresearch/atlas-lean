# Admissible

A path `p` is admissible for the support tree `S` and starting tree `base` when its entries
are distinct nodes of `S` outside `base`, each entry after the first is a child in `S` of the entry
before it, and for every `j ≤ |p|` the set `base` together with the first `j` entries is a tree of
`S` (it contains the root of `S` and the parent of each of its nodes). The path lists the fresh
additions in order, omitting the starting tree.
