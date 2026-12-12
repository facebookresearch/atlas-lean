# Pooling-based estimation recovers the biases from expected counts while fewer than half the genes are differentially expressed

**Pooling-based estimation recovers the biases from expected counts while fewer than half
the genes are differentially expressed.** Let `θ i` be the cell-specific biases, `t i > 0` the
adjustment factors, and `μ i j` the expected number of transcripts of gene `j` in cell `i`, so
that `θ i * μ i j` is the expected count. Suppose that

* no gene is silent in every cell, `∃ i, 0 < μ i j` (such systematic zeros are removed before
  normalization: Lun, Bach and Marioni (2016), "The origin of zero counts in scRNA-seq data");
* fewer than half of the `g` genes are differentially expressed between cells,
  `2 * #{j | ∃ i i', μ i j ≠ μ i' j} < g`;
* the pools `P` determine a vector from its pool sums: `∑ i ∈ S, a i = 0` for every `S ∈ P`
  only for `a = 0`.

Then `poolFits`, the pooling-based estimator of `sizeFactorNormalization` (whose
`pooledSizeFactors t P` is `poolFits` of the counts), applied to the expected counts has exactly
one least-squares fit, `fun i => θ i / c` with `c = (∑ k, θ k / t k) / n`: it recovers the biases
up to one common factor `1 / c`, which is positive when the biases are and there is a cell. The
expected counts follow the model of Lun, Bach and Marioni (2016), "Summation and deconvolution
with linear equations", and the condition on differential expression is that of their
"Clustering to weaken the non-DE assumption". `poolFits` solves the system of their equation (1)
by unweighted least squares over the pools `P`, without the low-weight equation for each single
cell ("Constructing the linear system by selecting cell pools") and the non-negativity constraint
("Obtaining sensible least-squares solutions") of their method.
