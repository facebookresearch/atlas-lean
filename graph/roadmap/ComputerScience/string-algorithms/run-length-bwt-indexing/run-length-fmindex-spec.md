# Correctness of the run-length FM-index

For a finite text `t` over a linearly ordered
alphabet, let `r = runCount t` be the number of runs of `bwt t` (sentinel included). The transform
is stored as its run letters and run lengths (`runEncode`), with rank structures over the run
heads (`runStartPositions`, `headRank`): the encoding and the run-start directory each hold
one entry per run (`r` entries each). A rank query `rank_c(BWT, j)` is answered from the
stored encoding alone (`runRank` over `runEncode (bwt t)`). At prefix length `j = 0` the rank
is zero. For `0 < j ≤ (bwt t).length`, the predecessor selects the run containing zero-based
position `j - 1`. Its contribution is `j` minus its start if its head is the queried letter,
and zero otherwise. Backward search over the encoding (`runBackwardSearch`, with the `C` table
`countLessOf` also derived from the encoding) returns the same interval as
`backwardSearch`. Indexing is zero-based with half-open intervals
`[sp, ep)`; `rank L c r` counts `c` in the first `r` letters, the one-based `BWT[1..j]`.
Rank queries are in bounds (`r ≤ |bwt|`).

## Sources

- V. Mäkinen and G. Navarro, *Succinct Suffix Arrays Based on Run-Length Encoding*, Nordic Journal of Computing 12(1) (2005); T. Gagie, G. Navarro and N. Prezza, *Fully Functional Suffix Trees and Optimal Text Searching in BWT-Runs Bounded Space*, Journal of the ACM 67(1) (2020), SODA (2018), arXiv:1809.02792.
