# Read data of a gene

A gene with `n + 1` isoforms and samples indexed by `D`: sample `d`
has `reads d` reads, and `lik d i j` is the generating probability `h_{i,j}^{(d)}` of read `i` of
sample `d` given that it comes from isoform `j`.

## Sources

- W. V. Li, A. Zhao, S. Zhang and J. J. Li, *MSIQ: Joint Modeling of Multiple RNA-seq Samples for Accurate Isoform Quantification*, arXiv:1603.05915v3 (2017), <https://doi.org/10.48550/arXiv.1603.05915>, Section 2.2 (the reads `R^{(d)}` and their number `n_d`) and Section 2.4 (the generating probabilities `h_{i,j}^{(d)}` in (2.1)).
