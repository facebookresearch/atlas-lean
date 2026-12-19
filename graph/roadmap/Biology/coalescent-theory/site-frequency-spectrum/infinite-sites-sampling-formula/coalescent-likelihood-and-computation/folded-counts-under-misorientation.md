# Folded counts are invariant under misorientation

Fix $n \ge 2$ sampled gene copies and a finite set of biallelic segregating sites. Let $\xi$ be the true unfolded spectrum and $\xi^{\mathrm{obs}}$ the spectrum after [reversing the ancestral and derived labels](misorientation-model.md) at any subset of the sites. The two [folded spectra](../../expected-site-frequency-spectrum/folded-count.md) agree for this sample:

$$\xi^{\mathrm{obs}}_i + \xi^{\mathrm{obs}}_{n-i} = \xi_i + \xi_{n-i} \qquad (1 \le i < n/2).$$

When $n$ is even, the middle class is counted once and satisfies

$$\xi^{\mathrm{obs}}_{n/2} = \xi_{n/2}.$$

## Depends on

- [Misorientation of a segregating site](misorientation-model.md)
- [Folded site frequency spectrum](../../expected-site-frequency-spectrum/folded-count.md)

## Sources

- P. Duchen, D. Živković, S. Hutter, W. Stephan and S. Laurent, *Demographic Inference Reveals African and European Admixture in the North American Drosophila melanogaster Population*, Genetics 193 (2013), 291–301, Discussion, final sentence of the paragraph comparing the Zimbabwe spectrum with the bottleneck prediction in Figure 2 (invariance under polarization). <https://pmc.ncbi.nlm.nih.gov/articles/PMC3527251/>
- G. Achaz, *Frequency Spectrum Neutrality Tests: One for All and All for One*, Genetics 183 (2009), 249–258, Model, Without an outgroup, definition of $\eta_i$ immediately before Eq. (10) (midpoint convention). <https://pmc.ncbi.nlm.nih.gov/articles/PMC2746149/#sec3>
