# Permutation moments of gene-level covariance statistics

**Setting.** For $n$ subjects let $Y$ be a real phenotype or treatment row and $X_g,X_h,X_r,X_s$ real gene expression rows. Each row sums to zero. The genes need not be distinct. The association of gene $g$ with $Y$ is $\hat\beta_g = \frac1n\sum_{i=1}^n X_{gi}Y_i$. Choose one permutation $\pi$ uniformly from all $n!$ permutations, even when values tie, and use it for every gene:

$$\tilde\beta_g = \frac1n\sum_{i=1}^n X_{gi}Y_{\pi(i)}.$$

Write

$$\mu_2 = \tfrac1n\textstyle\sum_i Y_i^2,\quad \mu_4 = \tfrac1n\sum_i Y_i^4,\quad \bar X_{gh} = \tfrac1n\sum_i X_{gi}X_{hi},\quad \bar X_{ghrs} = \tfrac1n\sum_i X_{gi}X_{hi}X_{ri}X_{si}.$$

**Fourth moments (Lemma 2).** For $n \ge 4$,

$$\mathbb{E}[\tilde\beta_g\tilde\beta_h\tilde\beta_r\tilde\beta_s] = \begin{pmatrix}\mu_2^2 & \mu_4\end{pmatrix} A^{\top}B \begin{pmatrix}\bar X^{*}_{ghrs}/n^2\\ \bar X_{ghrs}/n^3\end{pmatrix},\qquad \bar X^{*}_{ghrs} = \bar X_{gh}\bar X_{rs} + \bar X_{gr}\bar X_{hs} + \bar X_{gs}\bar X_{hr},$$

with the $5\times 2$ matrices (rows indexed by the index patterns four-of-a-kind, three-of-a-kind, two pairs, one pair, all distinct)

$$A = \begin{pmatrix} 0 & 1\\ 0 & -\frac{1}{n-1}\\ \frac{n}{n-1} & -\frac{1}{n-1}\\ -\frac{n}{(n-1)(n-2)} & \frac{2}{(n-1)(n-2)}\\ \frac{3n}{(n-1)(n-2)(n-3)} & -\frac{6}{(n-1)(n-2)(n-3)}\end{pmatrix},\qquad B = \begin{pmatrix}0&1\\0&-4\\1&-3\\-2&12\\1&-6\end{pmatrix}.$$

## Expansion

The entries of $A(\mu_2^2,\mu_4)^\top$ are the expectations of the five products

$$\tilde Y_i^4,\quad \tilde Y_i^3\tilde Y_j,\quad \tilde Y_i^2\tilde Y_j^2,\quad \tilde Y_i^2\tilde Y_j\tilde Y_k,\quad \tilde Y_i\tilde Y_j\tilde Y_k\tilde Y_\ell,$$

where $\tilde Y_i=Y_{\pi(i)}$ and $i,j,k,\ell$ are distinct. Each row of $B$ gives the matching sum of products of expression values divided by $n^4$, in terms of $\bar X^*_{ghrs}/n^2$ and $\bar X_{ghrs}/n^3$.

## Related moments

For $n\ge 2$, the [mean](../../../../Probability/hypothesis-testing/rank-and-permutation-tests/permutation-tests/expect-beta.md) is zero. The [mixed second moment](../../../../Probability/hypothesis-testing/rank-and-permutation-tests/permutation-tests/expect-beta-mul.md) and the [covariance](../../../../Probability/hypothesis-testing/rank-and-permutation-tests/permutation-tests/covariance-beta.md) agree:

$$\mathbb{E}[\tilde\beta_g\tilde\beta_h] = \operatorname{cov}(\tilde\beta_g,\tilde\beta_h) = \frac{\mu_2\,\bar X_{gh}}{n-1}.$$

If $\mu_2,\bar X_{gg},\bar X_{hh}$ are all strictly positive, both statistics have positive variance and their [Pearson correlation](../../../../Probability/hypothesis-testing/rank-and-permutation-tests/permutation-tests/correlation-beta.md) equals the sample correlation of genes $g$ and $h$. No correlation is asserted for a constant row.

For $n\ge 4$, the [covariance of the squares](../../../../Probability/hypothesis-testing/rank-and-permutation-tests/permutation-tests/covariance-beta-sq.md) uses the fourth moment with indices $(g,g,h,h)$ minus $\mathbb{E}[\tilde\beta_g^2]\,\mathbb{E}[\tilde\beta_h^2]$.

## Sources

- Larson JL, Owen AB. Moment based gene set tests. *BMC Bioinformatics* 16:132 (2015), Methods: Lemma 1, Corollary 1, Lemma 2, Corollary 2, Eq. 6. <https://doi.org/10.1186/s12859-015-0571-7>. PMCID: PMC4419444.
