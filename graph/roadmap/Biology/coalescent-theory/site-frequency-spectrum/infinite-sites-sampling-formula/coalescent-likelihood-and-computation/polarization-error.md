# Effect of polarization error on the site-frequency spectrum

Suppose that at each segregating site the ancestral state, inferred from an outgroup, is wrong independently with probability $\varepsilon$, so that a site with $i$ derived copies among $n$ is recorded with $n - i$, and let $\xi_i$ and $\xi^{\mathrm{obs}}_i$ be the true and the recorded unfolded spectra. Then (Tataru, Mollion, Glémin and Bataillon 2017, Methods, Eq. (7))

$$E\bigl[\xi^{\mathrm{obs}}_i\bigr] = (1 - \varepsilon)\,E[\xi_i] + \varepsilon\,E[\xi_{n-i}], \qquad 1 \le i \le n - 1,$$

while the folded spectrum, $\eta_i = \xi_i + \xi_{n-i}$ for $1 \le i < n/2$ and $\eta_{n/2} = \xi_{n/2}$ for even $n$, which counts the sites at frequencies $i/n$ and $1 - i/n$ together and needs no outgroup (Achaz 2009, Model), is unchanged, the class $i = n/2$ being mapped to itself. Under Kingman's coalescent, substituting $E[\xi_i] = \theta/i$ gives $E[\xi^{\mathrm{obs}}_i] = \theta\bigl((1 - \varepsilon)/i + \varepsilon/(n - i)\bigr)$. Baudry and Depaulis (2003, Abstract) report that empirically derived misorientation rates strongly affect Fay and Wu's $H$, especially for large samples, and Gutenkunst, Hernandez, Williamson and Bustamante (2009, Results) correct observed unfolded spectra for ancestral misidentification before inference.

## Depends on

- [Misorientation of a segregating site](misorientation-model.md)
- [Folded site frequency spectrum](../../expected-site-frequency-spectrum/folded-count.md)
- [Holding times of Kingman's coalescent](../../../kingman-s-coalescent-and-watterson-s-estimator/kingman-times.md)
- [Random-joining law on block-size lists](../../expected-site-frequency-spectrum/random-joining.md)
- [Total branch length subtending $i$ sample copies](../../expected-site-frequency-spectrum/sfs-length.md)
- [Fay and Wu's $H$ statistic](../../site-frequency-spectrum-under-variable-populatio/fay-wu-h.md)

## Proof depends on

- [Expected unfolded counts after polarization](expected-unfolded-counts-after-polarization.md)
- [Folded counts are invariant under misorientation](folded-counts-under-misorientation.md)
- [Expected site frequency spectrum](../../expected-site-frequency-spectrum/integral-sfs.md)
- [Fay and Wu's $H$ has mean zero at constant size](../../site-frequency-spectrum-under-variable-populatio/integral-fay-wu-h.md)

## Expansion

Apply the [sitewise error model](misorientation-model.md) independently across segregating sites. Distinguish the [expectation of each recorded class](expected-unfolded-counts-after-polarization.md) from the [equality of folded counts in each sample](folded-counts-under-misorientation.md).

For the separate high-frequency target, take $n \ge 3$, $\theta > 0$ and $0 < \varepsilon \le 1$ under constant-size neutrality. Is the recorded mean strictly larger than the true mean in every class $n/2 < i < n$? Does Fay and Wu's $H$ still have mean zero? Consider $n=2$, $\theta=0$ and $\varepsilon=0$ separately.

For correction by fitting the error rate, see [Estimating polarization error from the unfolded spectrum](estimating-polarization-error.md). Distinguish this from correcting the data with a context-dependent substitution model, as in Gutenkunst et al. (2009, Methods, Data, second paragraph; Results, Expansion out of Africa, first paragraph).

## Sources

- P. Tataru, M. Mollion, S. Glémin and T. Bataillon, Inference of distribution of fitness effects and proportion of adaptive substitutions from polymorphism data, Genetics 207 (2017), 1103–1119, Methods (Unfolded SFS and ancestral misidentification), Eq. (7). <https://doi.org/10.1534/genetics.117.300323>
- G. Achaz, Frequency spectrum neutrality tests: one for all and all for one, Genetics 183 (2009), 249–258, Model. <https://doi.org/10.1534/genetics.109.104042>
- E. Baudry and F. Depaulis, Effect of misoriented sites on neutrality tests with outgroup, Genetics 165 (2003), 1619–1622, Abstract. <https://doi.org/10.1093/genetics/165.3.1619>
- R. N. Gutenkunst, R. D. Hernandez, S. H. Williamson and C. D. Bustamante, Inferring the joint demographic history of multiple populations from multidimensional SNP frequency data, PLoS Genet. 5 (2009), e1000695, Results. <https://doi.org/10.1371/journal.pgen.1000695>
