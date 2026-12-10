# Error region

For a solidity predicate `solid` on words, an error region of a read `r` is
an interval `[b, e]` of start positions of `k`-mers of `r` (`b ≤ e` and `e + k ≤ |r|`) all of
whose `k`-mers `S_k(q)`, `b ≤ q ≤ e`, are weak (not solid), and which is maximal: `b = 0` or
`S_k(b - 1)` is solid, and `e + k = |r|` or `S_k(e + 1)` is solid. The source then extends such
intervals by clustering the `k`-counts; that step is not part of this definition.

## Sources

- P. Skums, Z. Dimitrova, D. S. Campo, G. Vaughan, L. Rossi, J. C. Forbi, J. Yokosawa, A. Zelikovsky and Y. Khudyakov, "Efficient error correction for next-generation sequencing of viral amplicons", BMC Bioinformatics 13(Suppl 10) (2012), S6, Methods, section "KEC algorithm", step (3) "Finding error regions".
