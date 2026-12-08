# ZIPFA model and alternating EM fitting

Let the counts have positive row totals and let
the library sizes be the row totals divided by `libraryMedian A`, the median of the row totals,
which averages the two middle totals for an even number of rows. Then that median is positive,
the factor dimension `K` is below both array dimensions, the shape `τ` is positive and every
library size `Nᵢ` is positive. In each cell the log-rate is `∑ₖ Uᵢₖ Vⱼₖ`, the log-mean is
`log Nᵢ` plus the log-rate, the log-odds of a structural zero is `-τ` times the log-rate, so the
structural-zero probability is `1 / (1 + λ ^ τ)` with `λ` the rate, and the cell law is the
mixture of a point mass at zero with that probability and the Poisson law with that mean; a zero
is observed with probability `p + (1 - p) e ^ (-mean)`. The map `x ↦ 1 / (1 + (e ^ x) ^ τ)` is
strictly decreasing. The count law is the product of the cell laws, its mass at `A` is the
displayed product, and it equals the masked likelihood over all cells.

For every cell set `S` and fixed block, parameters with the same library sizes and fixed block
that maximize the block EM objective `emQ` give a generalized EM step. Along every alternating fit
from `P` whose blocks are runs of generalized EM steps, beginning with scores fixed, the library
sizes stay fixed and the masked likelihood over `S` never decreases, lies in `(0, 1]` and
converges to a limit in `[0, 1]`.

## Sources

- T. Xu, R. T. Demmer and G. Li, "Zero-inflated Poisson factor model with application to microbiome read counts", Biometrics, <https://doi.org/10.1111/biom.13272> (PMC7594114): Section 2.1 and equation (1) for the model and likelihood, and Section 2.2 for the alternating maximization of the likelihood. The generalized-EM, masked-likelihood form is derived here.
