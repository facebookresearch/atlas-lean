# Network features

For isoforms with genes `geneOf` and dropped isoforms `drop`, the features
are the total expression of each gene `g` (`Sum.inl g`) and the isoform ratio of each isoform `k`
other than `drop (geneOf k)` (`Sum.inr`).

## Sources

- A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Methods, "Preprocessing for per-tissue TWNs".
