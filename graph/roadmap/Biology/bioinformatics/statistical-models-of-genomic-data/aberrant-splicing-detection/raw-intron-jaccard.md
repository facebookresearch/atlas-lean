# Raw Intron Jaccard

The raw intron Jaccard index of the intron `j = (d, a)`: `none` when no read gives evidence at
its donor or its acceptor (the union `D ∪ A` of the donor-associated observations `D` at `d` and
the acceptor-associated observations `A` at `a` is empty), and otherwise `some (intronJaccard j)`,
the ratio `|D ∩ A| / |D ∪ A|`.
