# Freeman-Tukey variance-stabilizing transform for Poisson counts

For a count $X \sim \mathrm{Poisson}(\lambda)$ with $\lambda > 0$, the Freeman-Tukey transform is

$$\mathrm{FT}(X) = \sqrt{X} + \sqrt{X + 1}.$$

In single-cell copy-number inference the transformed counts are further log-transformed, $\log\bigl(\sqrt{X} + \sqrt{X+1}\bigr)$, before smoothing along the genome.

## Expansion

- Show that $\operatorname{Var}\bigl(\mathrm{FT}(X)\bigr) \to 1$ and $\mathbb{E}\bigl[\mathrm{FT}(X)\bigr] = 2\sqrt{\lambda} + O(\lambda^{-1/2})$ as $\lambda \to \infty$ (derived; not stated in a source read here).

## Sources

- R. Gao et al., "Delineating copy number and clonal substructure in human tumors from single-cell transcriptomes", Nature Biotechnology 39 (2021) 599-608, Methods, "Preprocessing and transformation of scRNA-seq data". <https://doi.org/10.1038/s41587-020-00795-2> (PMC8122019)
- M. F. Freeman, J. W. Tukey, "Transformations related to the angular and the square root", Annals of Mathematical Statistics 21(4) (1950) 607-611. <https://doi.org/10.1214/aoms/1177729756>
