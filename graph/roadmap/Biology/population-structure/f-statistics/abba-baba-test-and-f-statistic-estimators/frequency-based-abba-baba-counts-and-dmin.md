# Frequency-based ABBA–BABA counts and the minimum D statistic of a trio

Let $P_1, P_2, P_3$ be three populations and $O$ an outgroup, and let $\hat p_{ij} \in [0, 1]$ be the estimated derived-allele frequency in
$P_j$ at biallelic site $i \in \{1,\dots,n\}$, where the outgroup carries the ancestral allele ($\hat p_{iO} = 0$). Define

$$n_{ABBA} = \sum_{i=1}^n (1-\hat p_{i1})\,\hat p_{i2}\,\hat p_{i3}, \qquad
n_{BABA} = \sum_{i=1}^n \hat p_{i1}\,(1-\hat p_{i2})\,\hat p_{i3}, \qquad
n_{BBAA} = \sum_{i=1}^n \hat p_{i1}\,\hat p_{i2}\,(1-\hat p_{i3}),$$

the expected numbers of sites with each pattern when one allele is independently drawn from each population at a site; independence across sites is not required, and, when $n_{ABBA} + n_{BABA} > 0$,

$$D = \frac{n_{ABBA} - n_{BABA}}{n_{ABBA} + n_{BABA}} .$$

For a trio $\{X, Y, Z\}$ there are three assignments of which population plays $P_3$; each uses two of the three pattern totals
$n_{ABBA}, n_{BABA}, n_{BBAA}$ computed for one fixed labelling, and for each, $D$ is computed with $P_1, P_2$ ordered so that
$D \ge 0$. The **$D_{\min}$ score** of the trio is the minimum of these three values of $D$, that is

$$D_{\min} = \min_{\{u, v\}} \frac{|u - v|}{u + v},$$

the minimum over the three pairs $\{u, v\}$ of the totals $n_{ABBA}, n_{BABA}, n_{BBAA}$ (all assumed to have $u + v > 0$). It
minimizes the normalized differences, not their numerators: for totals $1, 3, 6$ the smallest raw difference $|1 - 3|$ gives
$2/4$, while $D_{\min} = 3/9$.

Each of the three values of $D$ is nonnegative and is the absolute value of the $D$ of its arrangement before ordering; so $D_{\min} \ge 0$, and $D_{\min}$ is at most the absolute value of $D$ in every arrangement. Under a tree with no gene flow, for the fixed true arrangement, with $P_3$ the outgroup to $(P_1, P_2)$, the expected counts satisfy $E[n_{ABBA}] = E[n_{BABA}]$: precisely, at each site use a finite-edge drift model on a probability space, with square-integrable root and increments and mutually orthogonal increments on distinct edges. Require all frequencies to lie in $[0,1]$, the outgroup to be ancestral, and the unpolarized ABBA and BABA expectations to be integrable. For every edge $e$, require $(w_{1e}-w_{2e})(w_{3e}-w_{Oe})=0$, where $w_{je}$ is the model's edge weight for population $j$. This is the nonoverlap condition on the two contrasts.

For general $\hat p_{iO} \in [0, 1]$, the unpolarized pattern sums
$n_{ABBA} = \sum_i [(1-\hat p_{i1})\hat p_{i2}\hat p_{i3}(1-\hat p_{iO}) + \hat p_{i1}(1-\hat p_{i2})(1-\hat p_{i3})\hat p_{iO}]$ and
$n_{BABA} = \sum_i [\hat p_{i1}(1-\hat p_{i2})\hat p_{i3}(1-\hat p_{iO}) + (1-\hat p_{i1})\hat p_{i2}(1-\hat p_{i3})\hat p_{iO}]$ reduce to the polarized ones when $\hat p_{iO} = 0$, and when $n_{ABBA} + n_{BABA} > 0$ their $D$ is the negative of Patterson's four-population $D$,

$$
\frac{\sum_i (\hat p_{i1} - \hat p_{i2})(\hat p_{i3} - \hat p_{iO})}{\sum_i (\hat p_{i1} + \hat p_{i2} - 2\hat p_{i1}\hat p_{i2})(\hat p_{i3} + \hat p_{iO} - 2\hat p_{i3}\hat p_{iO})} ;
$$

swapping $P_1$ and $P_2$ reconciles the signs.

## Sources

- M. Malinsky, M. Matschiner, and H. Svardal, "Dsuite ‐ Fast D ‐statistics and related admixture evidence from VCF files", Molecular Ecology Resources (2020), <https://doi.org/10.1111/1755-0998.13265> (PMC7116594).
- M. Malinsky, H. Svardal, A. M. Tyers et al., "Whole-genome sequences of Malawi cichlids reveal multiple radiations interconnected by gene flow", Nature Ecology & Evolution 2 (2018), 1940–1955, <https://doi.org/10.1038/s41559-018-0717-x>.
