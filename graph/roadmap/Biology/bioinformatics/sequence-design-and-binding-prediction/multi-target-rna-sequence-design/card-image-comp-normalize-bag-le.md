# At most `w + 1` component labels per bag

For a tree decomposition of width at most `w`,
every bag of the elimination form carries at most `w + 1` component labels, so
`precomputationCost_ccAdm_le` applies with `c = w + 1`.

## Sources

- S. Hammer, W. Wang, S. Will and Y. Ponty, "Fixed-parameter tractable sampling for RNA design with multiple target structures", BMC Bioinformatics 20 (2019), 209, Theorem 1 (remark after it: `c ≤ w + 1`).
