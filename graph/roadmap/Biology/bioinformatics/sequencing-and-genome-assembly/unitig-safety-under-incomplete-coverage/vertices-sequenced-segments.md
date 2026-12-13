# The sequenced segments keep the `k`-mers of the reads

Let `1 ≤ k`, let `X` be a genome and
let `R` be a finite set of read intervals `[r₁, r₂)` with `r₁ ≤ r₂ ≤ |X|`. Then the `k`-mers of the
sequenced segments are those of the reads (`DeBruijnJunctions.vertices`):
`vertices (sequencedSegments X R k) k = vertices (R.image (window X)) k`, so both define the same
de Bruijn graph.

## Sources

- derived from A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753, doi:10.1101/gr.276601.122, Methods (Safety of unitigs: the read set that induced the segments is irrelevant).
