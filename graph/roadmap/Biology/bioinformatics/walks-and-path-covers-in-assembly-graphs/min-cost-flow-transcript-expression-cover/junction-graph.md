# Junction graph of read counts

For read counts `w : V → V → ℕ`, where `w u v` counts the
reads spanning the junction from `u` to `v`, the digraph on `V` with an arc from `u` to `v`
exactly when `0 < w u v`.

## Sources

- J. Liu, G. Li, Z. Chang, T. Yu, B. Liu, R. McMullen, P. Chen and X. Huang, *BinPacker: packing-based de novo transcriptome assembly from RNA-seq data*, PLoS Comput. Biol. 12(2) (2016) e1004772, Methods, Section 2 (edge weights are the numbers of reads spanning the junctions).
