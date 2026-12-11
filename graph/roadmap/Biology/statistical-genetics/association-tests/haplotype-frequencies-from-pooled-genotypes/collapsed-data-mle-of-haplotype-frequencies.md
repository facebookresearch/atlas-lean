# Collapsed-data estimator of haplotype frequencies from pooled genotypes

**Setting.** Haplotypes over $L$ diallelic loci are vectors $y\in\Omega = \{0,1\}^L$ with population frequencies $f(y)$, where $0$ is the ancestral haplotype with no variant. There are $n$ pools, each of $k$ diploid individuals, so a pool holds $K = 2k$ independent haplotypes $Y_{i1},\dots,Y_{iK}$. Only the pool totals $T_i = \sum_{j=1}^K Y_{ij}$ are observed. The collapsed data keep only whether each allele count is zero:

$$Z_i = \Big(\mathbb{1}\{T_{1i}\ge 1\},\dots,\mathbb{1}\{T_{Li}\ge 1\}\Big),$$

as in group testing. Let $g$ be the law of $Z_i$, and for a set of loci $\Lambda$ let $f_0(\Lambda) = \mathbb{P}(Y_{lij} = 0,\ l\in\Lambda)$ and $g_0(\Lambda) = \mathbb{P}(Z_{li} = 0,\ l\in\Lambda)$.

**Estimator.** Since all $K$ haplotypes must carry $0$ at every locus of $\Lambda$, $g_0(\Lambda) = f_0(\Lambda)^K$. The proportion $n_{Z0}(\Lambda)/n$ of pools with zero counts at all loci of $\Lambda$ estimates $g_0(\Lambda)$; the source calls it the collapsed data MLE of $g_0(\Lambda)$. Inclusion-exclusion then gives the estimator that the source calls the collapsed data MLE of each haplotype frequency:

$$\hat f_{CD}(y) = \Big(\frac{n_{Z0}(\Lambda(y))}{n}\Big)^{1/K} + \sum_{r=1}^{m}(-1)^r\sum_{\substack{S\subset\Lambda'(y)\\|S| = r}}\Big(\frac{n_{Z0}(\Lambda(y)\cup S)}{n}\Big)^{1/K},$$

where $\Lambda(y) = \{l: y_l = 0\}$, $\Lambda'(y) = \{l: y_l = 1\}$ and $m = |\Lambda'(y)|$.

## Remarks

**The source's version.** The source writes (Methods):

> Kuk *et al.*[29] argued that the MLE of $g_0(\Lambda)$ based on the collapsed data $Z_1,\cdots,Z_n$ is given by
>
> $$\hat g_0(\Lambda)=\frac{n_{Z0}(\Lambda)}{n},$$
>
> where $n_{Z0}(\Lambda)$ is the number of pools with zero allele counts at the positions specified by $\Lambda$.

and, after the inclusion-exclusion step:

> Kuk *et al.*[29] obtained […] as the collapsed data MLE of $f(y)$

(formula elided; stated above).

**The source's claims beyond the statement above.** On efficiency the source continues:

> Since the collapsed data is a reduction of the pooled data, the collapsed data MLE is less efficient than the pooled data MLE. Kuk *et al.*[29] showed that the loss of estimation efficiency due to the collapsing of pooled data is not large for rare variants and small pool size. However, if the pool size is moderate or large, which is recommended from the cost saving point of view, an estimator based on the original pooled data without collapsing can be substantially more efficient than the collapsed data MLE.

## Sources

- Kuk AY, Li X, Xu J, Xu J. An EM algorithm based on an internal list for estimating haplotype distributions of rare variants from pooled genotype data. *BMC Genetics* 14:82 (2013), Methods, Eq. 1. <https://doi.org/10.1186/1471-2156-14-82>. PMCID: PMC3847674.
