# Freeman-Tukey variance-stabilizing transform for Poisson counts

For a natural-valued count $X:\Omega\to\mathbb N$ on a measurable space with measure $P$, with $X \sim \mathrm{Poisson}(\lambda)$ and $\lambda\in\mathbb R_{\ge0}$ satisfying $\lambda > 0$, the Freeman-Tukey transform is

$$\mathrm{FT}(X) = \sqrt{X} + \sqrt{X + 1}.$$

Here the Poisson-law assumption includes $P$-almost-everywhere measurability of $X$ and states that its pushforward measure under $P$ is the Poisson measure of rate $\lambda$. Counts are cast to real numbers, and the displayed formula holds pointwise at every $\omega\in\Omega$.

The transform and its logarithmic refinement are recorded as a pair of functions $\Omega\to\mathbb R$, with the second component defined pointwise as the real logarithm of the first, $\log\bigl(\sqrt{X} + \sqrt{X+1}\bigr)$.

## Remarks

The source's claims beyond the statement above. Gao et al. (2021), Methods, "Preprocessing and transformation of scRNA-seq data": the raw UMI count matrix is transformed "using log-Freeman-Tukey Transformation (FTT)" "to stabilize variance", and a polynomial dynamic linear model is then applied "to smooth outliers in single cell UMI counts".

## Sources

- R. Gao et al., "Delineating copy number and clonal substructure in human tumors from single-cell transcriptomes", Nature Biotechnology 39 (2021) 599-608, Methods, "Preprocessing and transformation of scRNA-seq data". <https://doi.org/10.1038/s41587-020-00795-2> (PMC8122019)
- M. F. Freeman, J. W. Tukey, "Transformations related to the angular and the square root", Annals of Mathematical Statistics 21(4) (1950) 607-611. <https://doi.org/10.1214/aoms/1177729756>
