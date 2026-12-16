# Chain of k-mer anchors

`IsChain k s t c` holds when every entry `(i, j)` of `c` is an
anchor of `s` and `t` and consecutive entries increase strictly in both coordinates; consecutive
anchors may overlap.

## Sources

- J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n) time through an average-case analysis of the seed-chain-extend heuristic", Genome Research 33(7) (2023), Results, "Chaining".
