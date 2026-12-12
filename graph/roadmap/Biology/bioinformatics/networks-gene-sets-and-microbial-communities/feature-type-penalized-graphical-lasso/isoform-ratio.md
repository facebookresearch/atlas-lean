# Isoform ratio

The isoform ratio of isoform `k` is its abundance divided by the total
expression of its gene, `x k / totalExpression geneOf x (geneOf k)`. For an unexpressed gene this is
Lean's `x k / 0 = 0` (the source imputes these undefined ratios).

## Sources

- A. Saha, Y. Kim, A. D. H. Gewirtz et al., "Co-expression networks reveal the tissue-specific regulation of transcription and splicing", Genome Research 27 (2017), 1843–1858, Results, "Reconstructing Transcriptome-Wide Networks across human tissues", and Methods, "Preprocessing for per-tissue TWNs".
