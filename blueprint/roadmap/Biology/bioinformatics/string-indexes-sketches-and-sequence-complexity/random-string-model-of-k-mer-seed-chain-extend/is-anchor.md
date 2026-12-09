# k-mer anchor between two strings

`IsAnchor k s t i j` holds when the `k`-mers of `s` and
`t` (`kmers`) starting at positions `i` and `j`, counted from `0`, both exist and are equal.

## Sources

- J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n) time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7) (2023), Results, "Modeling seed-chain-extend", and Methods, Definition 3.
