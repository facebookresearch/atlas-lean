# Hypergeometric projection of joint allele-frequency spectra

Let $P \ge 1$ populations be sampled with $n_1, \dots, n_P$ gene copies, and let $S[d_1, \dots, d_P]$, for $0 \le d_j \le n_j$, be a joint allele-frequency spectrum with entries in $[0, \infty]$, such as the number of diallelic sites at which exactly $d_j$ of the $n_j$ copies sampled from population $j$ carry the derived allele, for every $j$. Fix a population $\alpha$ and an integer $m$ with $0 \le m \le n_\alpha$, and write an index as $(d, d_{-\alpha})$, with $d$ its coordinate $\alpha$ and $d_{-\alpha}$ its other coordinates. The projection of $S$ to sample size $m$ in population $\alpha$ is the spectrum indexed by $0 \le i \le m$ in coordinate $\alpha$ and by $d_{-\alpha}$ in the others, given by

$$(\Pi^\alpha_m S)[i, d_{-\alpha}] = \sum_{d=i}^{n_\alpha - m + i} \frac{\binom{m}{i}\binom{n_\alpha - m}{d - i}}{\binom{n_\alpha}{d}}\, S[d, d_{-\alpha}].$$

The weight of $S[d, d_{-\alpha}]$ equals $\binom{d}{i}\binom{n_\alpha - d}{m - i}\big/\binom{n_\alpha}{m}$, the [hypergeometric probability](../../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/marked-items-in-a-uniform-random-sample.md) that a subsample of $m$ of the $n_\alpha$ copies from population $\alpha$, drawn uniformly without replacement, contains exactly $i$ of the $d$ copies that carry the derived allele. So the projection of observed counts is their expected spectrum when such a subsample is drawn at every site.

Let $\phi \ge 0$ be a measurable function on $[0, 1]^P$, and let $M_n$ be the [expected joint spectrum](../expected-joint-allele-frequency-spectrum-and-poisson-likelihood.md) that binomial sampling of $n = (n_1, \dots, n_P)$ copies gives from it,

$$M_n[d_1, \dots, d_P] = \int_{[0, 1]^P} \prod_{j=1}^P \binom{n_j}{d_j} x_j^{d_j} (1 - x_j)^{n_j - d_j}\, \phi(x_1, \dots, x_P)\, dx_1 \cdots dx_P \in [0, \infty].$$

Then $\Pi^\alpha_m M_n = M_{n'}$, entry by entry in $[0, \infty]$, where $n'$ is $n$ with $n_\alpha$ replaced by $m$: binomial sampling is consistent under subsampling in each population. Projecting the populations in turn therefore gives $M_{n''}$ for every $n''$ with $0 \le n''_j \le n_j$ for all $j$.

## Depends on

- [Expected joint allele-frequency spectrum and its Poisson likelihood](../expected-joint-allele-frequency-spectrum-and-poisson-likelihood.md)
- [Marked items in a uniform random sample](../../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/marked-items-in-a-uniform-random-sample.md)

## Proof sketch

Both $\binom{n}{d}\binom{d}{i}\binom{n - d}{m - i}$ and $\binom{n}{m}\binom{m}{i}\binom{n - m}{d - i}$ count the pairs $(D, T)$ of subsets of $n$ labelled copies with $|D| = d$, $|T| = m$ and $|D \cap T| = i$, which gives the two forms of the weight. For every $x \in [0, 1]$, with $n = n_\alpha$ and $k = d - i$, the binomial theorem gives

$$\sum_{d=i}^{n - m + i} \frac{\binom{m}{i}\binom{n - m}{d - i}}{\binom{n}{d}} \binom{n}{d} x^d (1 - x)^{n - d} = \binom{m}{i} x^i (1 - x)^{m - i} \sum_{k=0}^{n - m} \binom{n - m}{k} x^k (1 - x)^{n - m - k} = \binom{m}{i} x^i (1 - x)^{m - i}.$$

Multiplying by the binomial weights of the other populations and by $\phi$, and integrating, gives the consistency, since the integral of a finite sum of nonnegative measurable functions is the sum of their integrals, also when some of these are infinite.

## Remarks

For one population and the classes $1 \le i \le m - 1$, the weights are those of the [hypergeometric projection of the site-frequency spectrum](../../../../coalescent-theory/site-frequency-spectrum/expected-site-frequency-spectrum/spectrum-subsampling-operator.md). When $m < n_\alpha$, a site with $0 < d < n_\alpha$ can contribute to the classes $i = 0$ and $i = m$, in which the subsample from population $\alpha$ carries no derived copy or only derived copies; for one population, a site that segregates in the sample can so project to the classes absent from or fixed in the subsample. Gutenkunst, Hernandez, Williamson and Bustamante project the observed joint spectra down to 20 copies per population, to account for missing data and to ease comparison between populations.

## Comparison with the sources

Gutenkunst et al. give the projection as equation (S12) of their Text S1, with the first form of the weight. They describe it as an average over all possible subsamples of size $m$ of the $n$ calls in one population, and as a simple extension, since the sampling in each population is independent of that in the others, of the one-population case, for which they cite Marth, Czabarka, Murvai and Sherry, Genetics 166 (2004), 351–372 (Text S1, ref. [7]); they also note that it can send segregating sites to the classes absent from or fixed in the sample. They state no consistency result. Jouganous, Long, Ragsdale and Gravel state the case of one population and $m = n - 1$ as the downsampling formula $\Phi_{n+1}(i+1) = \frac{i+2}{n+2}\Phi_{n+2}(i+2) + \frac{n-i+1}{n+2}\Phi_{n+2}(i+1)$, for the expected spectra $\Phi_n(i) = \int_0^1 \binom{n}{i} x^i (1-x)^{n-i} \phi\, dx$, which they consider for $1 \le i \le n - 1$ since $\Phi_n(0) = \Phi_n(n) = \infty$ in the infinite-sites model, and they apply such downsampling formulas in one coordinate of a two-population spectrum in their equation (A12). They also subsample computed spectra to smaller sample sizes: a spectrum computed for a sample size $n'$ larger than the desired $n$ is subsampled to $n$ after the integration (p. 1552), and a projection operator $P_{n_1, n_2}$ to sample size $(n_1, n_2)$ is applied to two-population spectra obtained from one for sample sizes $(n_1 + \nu, n_2)$ (Appendix B, p. 1562). The proof sketch derives this case, a projection to any smaller sample size in any of several populations, from the binomial theorem.

## Sources

- R. N. Gutenkunst, R. D. Hernandez, S. H. Williamson and C. D. Bustamante, Inferring the joint demographic history of multiple populations from multidimensional SNP frequency data, PLoS Genet. 5 (2009), e1000695, <https://doi.org/10.1371/journal.pgen.1000695>, Methods, equation (3), p. 3 (the expected joint spectrum by binomial sampling), and Methods, "Data", p. 5 (projection of the data to 20 samples per population); Text S1, Section 3.1, equation (S12), p. 7 (the projection).
- J. Jouganous, W. Long, A. P. Ragsdale and S. Gravel, Inferring the joint demographic history of multiple populations: beyond the diffusion approximation, Genetics 206 (2017), 1549–1567, <https://doi.org/10.1534/genetics.117.200493>, "Implementation and performance", p. 1552 (a spectrum computed for a larger sample size, subsampled after the integration); Appendix A, p. 1559 (the downsampling formula, and the downsampling formulas in one coordinate of a two-population spectrum, equation (A12)); Appendix B, p. 1562 (the projection operator $P_{n_1, n_2}$ applied to two-population spectra); and Appendix C, p. 1562 (expected spectra as integrals of the binomial weights against the density).
