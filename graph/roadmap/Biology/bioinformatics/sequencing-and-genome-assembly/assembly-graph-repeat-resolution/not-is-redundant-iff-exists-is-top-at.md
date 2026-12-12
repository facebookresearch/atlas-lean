# Good segments are top segments at event coordinates

Segment `i` of `S` is not redundant
exactly when there is an event coordinate `x` of `S` at which `i` is a top segment: `i` covers
`x` and no segment covering `x` has a larger score.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.2.3, Lemma 1 and its proof, <https://doi.org/10.1093/bioinformatics/bty597>.
