# Pairwise-difference normalization for differential expression

Gene expression measurements carry a per-sample effect shared by all genes. Global, quantile or rank normalization removes it but borrows information from differentially expressed genes, biasing two-group tests when up- and down-regulation are unbalanced. Taking differences between each gene and every other gene removes the per-sample effect exactly, and a robust summary of the resulting pairwise $t$-statistics recovers the oracle test statistic.

- [Gene Noise](gene-noise.md)
- [Noise Law](noise-law.md)
- [Sample Mean](sample-mean.md)
- [Sum Sq Dev](sum-sq-dev.md)
- [Pooled Var](pooled-var.md)
- [Pooled T](pooled-t.md)
- [Oracle Expr](oracle-expr.md)
- [Pair Diff](pair-diff.md)
- [Oracle Var](oracle-var.md)
- [Oracle T](oracle-t.md)
- [Pair T](pair-t.md)
- [Shrink Factor](shrink-factor.md)
- [Cond Mean T](cond-mean-t.md)
- [Law Median](law-median.md)
- [Cond Median T](cond-median-t.md)
- [Super-delta pairwise t-statistics and the oracle statistic](super-delta-pairwise-t-statistics-and-the-oracle-statistic.md)
