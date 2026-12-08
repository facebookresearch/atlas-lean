# XBWT run bound for grafted reads with errors

Let `G` be a word over a linearly ordered
alphabet and `reads` an arbitrary list of reads aligned to `G`. Then every XBWT `L` of
`graftedTree G reads` satisfies
`runCount L ≤ runCount ((bwt G.reverse).filter (· ≠ ⊥)) + 2 * ∑ errorTail G r`, the sum over
the reads: at most two runs more, for each letter of a read from its first difference with `G`
at the aligned position to its end, than the count of `runCount_eq_of_isXBWT`.

## Sources

- T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets", arXiv:1809.07320v5 (2021), Section 3, Theorem 2 and its proof.
