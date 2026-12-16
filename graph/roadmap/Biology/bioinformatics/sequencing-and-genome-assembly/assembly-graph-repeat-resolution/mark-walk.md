# Early-stopping marking walk

`markWalk S top l M` visits the list `l` in order. At a
segment `i` with `(S i).score = top` and `i ∉ M` it inserts `i` into `M` and goes on; at any
other segment it stops. It returns the final marked set and the number of segments visited,
counting the segment at which it stops; on the empty list it visits nothing.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.2.3 (revised `mark_good`), <https://doi.org/10.1093/bioinformatics/bty597>.
