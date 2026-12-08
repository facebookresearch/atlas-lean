# ZIPFA model and alternating EM fitting

Let `A` be an `n × m` array of counts whose row
totals are positive, and let `P` be ZIPFA parameters, with scores `U`, loadings `V`, shape `τ`,
factor dimension `K` and library sizes `Nᵢ` equal to the row totals divided by `libraryMedian A`,
the median of the row totals, which averages the two middle totals for an even number of rows. Then
that median is positive, `K` is below both array dimensions, `τ` is positive and every `Nᵢ` is
positive. In each cell the log-rate is `∑ₖ Uᵢₖ Vⱼₖ`, the rate `λᵢⱼ` is its exponential, the Poisson
mean `μᵢⱼ` has `log μᵢⱼ = log Nᵢ + ∑ₖ Uᵢₖ Vⱼₖ`, and the log-odds of a structural zero is `-τ` times
the log-rate, so the structural-zero probability is `pᵢⱼ = 1 / (1 + λᵢⱼ ^ τ)`. The cell law is the
mixture of a point mass at zero with probability `pᵢⱼ` and the Poisson law with mean `μᵢⱼ`, and a
zero is observed with probability `pᵢⱼ + (1 - pᵢⱼ) e ^ (-μᵢⱼ)`. The map `x ↦ 1 / (1 + (e ^ x) ^ τ)`
is strictly decreasing. The count law is the product of the cell laws, its mass at `A` is
`∏ᵢⱼ (pᵢⱼ [Aᵢⱼ = 0] + (1 - pᵢⱼ) μᵢⱼ ^ Aᵢⱼ e ^ (-μᵢⱼ) / Aᵢⱼ!)`, with `[Aᵢⱼ = 0]` equal to `1` if
`Aᵢⱼ = 0` and `0` otherwise, and it equals the masked likelihood over all cells.

For every cell set `S` and fixed block, parameters with the same library sizes and fixed block
that maximize the block EM objective `emQ` give a generalized EM step. Along every alternating fit
from `P` whose blocks are runs of generalized EM steps, beginning with scores fixed, the library
sizes stay fixed and the masked likelihood over `S` never decreases, lies in `(0, 1]` and
converges to a limit in `[0, 1]`.

## Sources

- T. Xu, R. T. Demmer and G. Li, "Zero-inflated Poisson factor model with application to microbiome read counts", Biometrics, <https://doi.org/10.1111/biom.13272> (PMC7594114): Section 2.1 and equation (1) for the model and likelihood, and Section 2.2 for the alternating maximization of the likelihood. The generalized-EM, masked-likelihood form is derived here.
