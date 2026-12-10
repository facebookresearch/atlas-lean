# Sweep over a list of coordinates

`sweepRun S l st` applies `sweepStep` at the
coordinates of `l` in order, with `walk` true at every coordinate except the last one.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.2.3, Algorithm 1, <https://doi.org/10.1093/bioinformatics/bty597>.
