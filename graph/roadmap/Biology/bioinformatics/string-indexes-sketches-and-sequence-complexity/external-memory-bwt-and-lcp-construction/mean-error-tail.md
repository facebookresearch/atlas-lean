# Average error tail of a readset

`meanErrorTail G reads` is the rational number
`(∑ errorTail G r) / |reads|`, the sum over the reads, which is `0` when `reads = []`.

## Sources

- T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets", arXiv:1809.07320v5 (2021), Section 3, Theorem 2 (the average distance `δ` from the first difference to the end of the substring).
