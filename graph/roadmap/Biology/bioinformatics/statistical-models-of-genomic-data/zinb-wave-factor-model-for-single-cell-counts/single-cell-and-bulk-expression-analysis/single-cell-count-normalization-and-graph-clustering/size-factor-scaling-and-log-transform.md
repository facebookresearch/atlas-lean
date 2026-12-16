# Size-factor scaling and the log(x+1) transform of single-cell counts

Let $C = (c_{ij})$ be a count matrix with cells $i = 1, \dots, n$ and genes $j = 1, \dots, g$, where $c_{ij} \in \mathbb{N}$ is the number of unique molecules of gene $j$ observed in cell $i$, and let $d_i = \sum_{j=1}^{g} c_{ij}$ be the count depth of cell $i$.

**Definition (global scaling normalization).** A size factor is a positive number $s_i$ per cell, and the normalized expression is $\tilde c_{ij} = c_{ij} / s_i$. Count-depth scaling takes $s_i = d_i / K$ for a constant $K$ and requires $d_i > 0$ (with $K = 10^6$ this is counts per million, with $K = \operatorname{median}_i d_i$ the median-depth convention). The high-count filtered variant uses one retained gene set for all cells, excluding every gene that carries at least $5\%$ of the counts of some cell,

$$G = \{\, j : c_{ij} < 0.05\, d_i \text{ for every cell } i \,\},$$

and sets $s_i \propto \sum_{j \in G} c_{ij}$, which requires this retained depth to be positive for every cell. Pooling-based estimation takes positive adjustment factors $t_i$ (the source sets $t_i$ to the library size of cell $i$) and a finite family $P$ of pools, each pool a set $S \subseteq \{1, \dots, n\}$ of cells. The target of a pool $S$ is the median over the genes of the ratio of the pool's summed adjusted counts to the mean adjusted count over all cells,

$$f_S = \operatorname{med}_{j = 1, \dots, g} \frac{\sum_{i \in S} c_{ij} / t_i}{\frac{1}{n} \sum_{i=1}^{n} c_{ij} / t_i}.$$

Two conventions fix this median. A gene with $\sum_{i=1}^{n} c_{ij} / t_i = 0$ gets the ratio $0$, by the convention $x / 0 = 0$, and still counts among the $g$ values. When $g$ is even the median is the upper of the two middle values: with $g = 2$ and ratios $1$ and $3$, $f_S = 3$, not $2$. The median of no values is $0$. The estimator returns every $s = (s_1, \dots, s_n)$ that minimises

$$\sum_{S \in P} \Bigl(\sum_{i \in S} s_i / t_i - f_S\Bigr)^2,$$

the unweighted least-squares fits of the pool equations $\sum_{i \in S} s_i / t_i = f_S$. See [recovery from expected counts](pool-fits-expected.md) for the exact fit, including the hypotheses on differentially expressed genes, genes silent in every cell, and the pool sums.

**Definition (log transform).** The normalized matrix is then mapped entrywise by $x \mapsto \log(x + 1)$.

**Properties.** Global scaling is a strictly positive rescaling of each row, so it preserves the zero pattern of the matrix: $\tilde c_{ij} = 0$ iff $c_{ij} = 0$, and the same holds after the log transform, since $\log(0 + 1) = 0$. Differences of log-transformed values are log ratios, $\log(\tilde c_{ij} + 1) - \log(\tilde c_{i'j} + 1) = \log\frac{\tilde c_{ij} + 1}{\tilde c_{i'j} + 1}$, so distances in the transformed space measure fold changes; the offset $1$ keeps the transform finite at zero counts.

## Remarks

The model behind count-depth scaling is that cells contained comparable numbers of mRNA molecules and that the observed depth differences arise from the sampling inherent in capture, reverse transcription and sequencing; under that model dividing by depth restores comparable relative abundances. The assumption fails when cells genuinely differ in total RNA content, which is what motivates excluding dominating genes from the depth, or estimating size factors from pools. Two cautions are worth stating precisely. First, scaling is a per-cell operation and therefore cannot remove gene-level or batch-level effects, which is why normalization is kept separate from correction. Second, the log transform is not variance stabilizing for these data, and where size-factor distributions differ systematically between compared groups it can create apparent differential expression; the transformed data are a working representation, not a distributional model. Scaling genes to zero mean and unit variance is a separate, optional choice that weights all genes equally and discards expression magnitude as a proxy for relevance.

**The source's claims beyond the statement above.** Luecken and Theis (2019), "Normalization", give three effects of the log transform on single-cell data: differences of transformed values are log fold changes (stated above), the dependence of the variance on the mean is weakened but not removed, and the skewness of the data is lowered, bringing them closer to the normal distribution that many downstream tools assume. For one random variable the moment versions are proved on other pages. For $X \ge 0$ almost surely with $\mathbb{E}|X|^3 < \infty$, the skewness of $\log(1 + X)$ is at most that of $X$, and both are $0$ when $\operatorname{Var} X = 0$ ([weak skewness bound](../../../../../../Probability/moments/variance-and-skewness-of-log-1-x/skewness-log-one-add-le.md)); it is strictly smaller unless $X$ almost surely takes at most two values ([strict skewness bound](../../../../../../Probability/moments/variance-and-skewness-of-log-1-x/skewness-log-one-add-lt.md)). For $X \ge 0$ almost surely with $\mathbb{E} X^2 < \infty$, $\operatorname{Var} \log(1 + X) \le \operatorname{Var} X$ ([variance bound](../../../../../../Probability/moments/variance-and-skewness-of-log-1-x/variance-log-one-add-le.md)), with strict inequality when $\operatorname{Var} X > 0$ ([strict variance bound](../../../../../../Probability/moments/variance-and-skewness-of-log-1-x/variance-log-one-add-lt.md)). The dependence on the mean remains for Poisson counts: no constant is the variance of $\log(1 + N)$ for every Poisson count $N$ of positive mean ([Poisson case](../../../../../../Probability/moments/variance-and-skewness-of-log-1-x/not-exists-variance-log-one-add-poisson.md)).

## Sources

- M. D. Luecken and F. J. Theis, "Current best practices in single-cell RNA-seq analysis: a tutorial", Molecular Systems Biology 15 (2019), e8746, "Normalization" and "Stages of pre-processed data" sections, <https://doi.org/10.15252/msb.20188746>, PMCID: PMC6582955.
- A. T. L. Lun, K. Bach and J. C. Marioni, "Pooling across cells to normalize single-cell RNA sequencing data with many zero counts", Genome Biology 17 (2016), 75, "The origin of zero counts in scRNA-seq data", "Summation and deconvolution with linear equations" (Eq. (1)) and "Clustering to weaken the non-DE assumption", <https://doi.org/10.1186/s13059-016-0947-7>, PMCID: PMC4848819, CC BY 4.0.
