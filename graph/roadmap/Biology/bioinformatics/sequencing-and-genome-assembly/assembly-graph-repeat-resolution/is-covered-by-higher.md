# Covered by `K` higher-scoring segments

Segment `i` of `S` is covered by `K`
higher-scoring segments when for every position `x` it covers, at least `K` segments `j` of `S`
cover `x` with `(S i).score < (S j).score`.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.3, <https://doi.org/10.1093/bioinformatics/bty597>; P. Berman, Z. Zhang, Y. I. Wolf, E. V. Koonin and W. Miller, "Winnowing sequences from a database search", Proceedings of the Third Annual International Conference on Computational Molecular Biology (1999), 50–58.
