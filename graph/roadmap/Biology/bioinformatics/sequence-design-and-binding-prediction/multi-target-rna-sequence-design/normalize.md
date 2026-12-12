# Elimination form of a tree decomposition

The cluster tree on the positions in which `x` has
separator `normSep x` and parent `normParent x`, ranked by `elimRank`. Its bags lie in bags of `D`
(`normalize_bag_subset`), so its width is at most that of `D` (`card_normalize_bag_le`), and every
hyperedge lies in one of its bags (`subset_bagOf_normHome`).

## Sources

- S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Methods, "Partition function and stochastic backtracking" (an equivalent cluster tree with singleton differences).
