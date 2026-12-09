# Average XBWT run excess per grafted read

Let `G` be a word over a linearly ordered
alphabet and `reads` a nonempty list of reads aligned to `G`. Then every XBWT `L` of
`graftedTree G reads` has, per read, at most twice the average error tail more runs than the
count of `runCount_eq_of_isXBWT`:
`(runCount L - runCount ((bwt G.reverse).filter (· ≠ ⊥))) / |reads| ≤ 2 * meanErrorTail G reads`
in `ℚ`.

## Sources

- T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets", arXiv:1809.07320v5 (2021), Section 3, Theorem 2 (at most `2δ` additional runs per substring).
