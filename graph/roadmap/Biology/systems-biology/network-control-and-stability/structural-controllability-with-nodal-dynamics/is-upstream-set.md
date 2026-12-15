# Is Upstream Set

A node set `D` is upstream if every node is reachable by a directed path from `D`,
following nonzero entries of `A` (edge `k → i` when `A i k ≠ 0`). Reachability includes
the empty path, so nodes of `D` are downstream of `D`. This is the power dominating set
condition of Cowan et al., Definition 1.
