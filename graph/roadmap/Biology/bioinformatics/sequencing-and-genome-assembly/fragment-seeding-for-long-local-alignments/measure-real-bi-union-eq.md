# Probability that some fragment is reported

Let `S` be a finite set of fragments whose
reports are independent measurable events `E t` of a measure `μ`, each of probability `p`. Then
the probability that at least one fragment of `S` is reported is `1 - (1 - p) ^ |S|`
(independence makes `μ` a probability measure, `iIndepSet.isProbabilityMeasure`).

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.1.1, <https://doi.org/10.1093/bioinformatics/bty597>.
