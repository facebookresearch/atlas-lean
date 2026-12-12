# Choice of least abundant isoforms

`drop` chooses a least abundant isoform of each gene for
the abundances `a`: for every isoform `k`, `drop (geneOf k)` is an isoform of the same gene with
`a (drop (geneOf k)) ≤ a k`.

## Sources

- A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods, "Preprocessing for per-tissue TWNs".
