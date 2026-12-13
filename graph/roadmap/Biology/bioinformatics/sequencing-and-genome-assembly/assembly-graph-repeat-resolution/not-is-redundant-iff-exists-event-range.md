# Good segments are maximal on some event range

With
`x₀ < x₁ < ⋯ < x_{k-1}` the event coordinates of `S` (`x_j = eventPoint S j`, indexed from `0`),
segment `i` is not redundant exactly when for some `j` with `j + 1 < k` the range
`[x_j, x_{j+1})` meets `[(S i).start, (S i).stop + 1)` and `i` is a top segment at `x_j`, that
is, `i` is active at `x_j` and has the maximum score among the segments active there.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.2.3, Lemma 1 and its proof, <https://doi.org/10.1093/bioinformatics/bty597>.
