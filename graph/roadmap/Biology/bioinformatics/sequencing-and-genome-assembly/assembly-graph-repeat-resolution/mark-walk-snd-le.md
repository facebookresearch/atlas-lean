# Walk visits: one per newly marked segment plus one

For every score `top`, list `l` and
marked set `M`, the number of segments visited by `markWalk S top l M` is at most the number of
segments it newly marks plus one.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.2.3, runtime argument before Theorem 1, <https://doi.org/10.1093/bioinformatics/bty597>.
