# Conditional spectrum likelihood across chromosome sample sizes

**Lemma (Adams and Hudson 2004, Introduction; Model and Methods, “Maximum-likelihood method,” equations (1)–(3) and (6), and “Required data,” final two sentences).** Partition a survey of mutually independent sites into $G$ groups by the number of chromosomes surveyed. In group $g$, each site is surveyed in $n_g\ge 2$ chromosomes and has the same category probabilities: $P_{g0}$ for a monomorphic site and $P_{gi}$ for a biallelic site with $i$ copies of the derived allele, for $1\le i<n_g$. Assume the ancestral state is known at polymorphic sites and that in each group $P_{g0}<1$ and $P_{g0}+\sum_{i=1}^{n_g-1}P_{gi}=1$, so the monomorphic and biallelic categories exhaust all outcomes. Set $p_{gi}=P_{gi}/(1-P_{g0})$, the probability of derived count $i$ conditional on the site being polymorphic.

Let $M_{gi}$ count the sites in group $g$ with derived count $i$, and let $S_g=\sum_{i=1}^{n_g-1}M_{gi}$ be the number of segregating sites in that group. For nonnegative integer counts $m_{gi}$ with $\sum_{i=1}^{n_g-1}m_{gi}=s_g$ for each $g$, and for totals whose joint conditioning event has positive probability, the conditional mass is

$$
\Pr\bigl((M_{gi})_{g,i}=(m_{gi})_{g,i}\mid S_1=s_1,\ldots,S_G=s_G\bigr)
=\prod_{g=1}^{G}\left[\frac{s_g!}{\prod_{i=1}^{n_g-1}m_{gi}!}\prod_{i=1}^{n_g-1}p_{gi}^{m_{gi}}\right].
$$

A factor with zero exponent is taken to be one. The likelihood uses the frequency counts and segregating-site total of each group, not its count of monomorphic sites. For comparison, see [Composite Likelihood factorization](../../expected-site-frequency-spectrum/composite-likelihood-factorization.md).

## Sources

- A. M. Adams and R. R. Hudson, Maximum-likelihood estimation of demographic parameters using the frequency spectrum of unlinked single-nucleotide polymorphisms, Genetics 168 (2004), 1699–1712, Introduction; Model and Methods: “Maximum-likelihood method,” equations (1)–(3) and (6); “Required data,” final two sentences. <https://doi.org/10.1534/genetics.104.030171>
