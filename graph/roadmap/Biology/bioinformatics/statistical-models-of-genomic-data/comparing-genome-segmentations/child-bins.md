# Bins of the children of a node

For coding trees placed one after another from `a`,
`childBins n a [] = []`, and `childBins n a (c :: cs)` is the list with head
`bins n a (a + width c)` and tail `childBins n (a + width c) cs`.

## Sources

- Y. W. Zhang, M. B. Wang, S. C. Li, "SuperTAD: robust detection of hierarchical topologically associated domains with optimized structural information", Genome Biology 22:45 (2021), Methods, Lemma 3.
