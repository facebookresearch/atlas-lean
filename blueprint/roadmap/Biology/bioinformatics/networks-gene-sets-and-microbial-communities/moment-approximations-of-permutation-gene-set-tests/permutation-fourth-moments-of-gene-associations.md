# Permutation fourth moments of gene associations

When the target variable of an expression experiment is shuffled at random, the association of each gene with it becomes a random quantity. This page asks for the mixed fourth moment of the permuted associations of four genes. It also asks for the covariance of two squared permuted associations.

**Setting.** An experiment has $n$ subjects, expression values $X_{gi}$ for genes $g$ and subjects $i$, and a target variable $Y_i$ (treatment or phenotype), each centered: $\sum_i Y_i = \sum_i X_{gi} = 0$. The association of gene $g$ with $Y$ is $\hat\beta_g = \frac1n\sum_{i=1}^n X_{gi}Y_i$. Let $\pi$ be a uniform random permutation of $\{1,\dots,n\}$, equal to each of the $n!$ permutations with probability $1/n!$. Permuting $Y$ uniformly at random (with $X, Y$ fixed) gives $\tilde Y_i = Y_{\pi(i)}$ and $\tilde\beta_g = \frac1n\sum_{i=1}^n X_{gi}\tilde Y_i$. Means and covariances of permuted quantities are taken over $\pi$ with $X$ and $Y$ held fixed. Write

$$\mu_2 = \tfrac1n\textstyle\sum_i Y_i^2,\quad \mu_4 = \tfrac1n\sum_i Y_i^4,\quad \bar X_{gh} = \tfrac1n\sum_i X_{gi}X_{hi},\quad \bar X_{ghrs} = \tfrac1n\sum_i X_{gi}X_{hi}X_{ri}X_{si},$$

$$\bar X^{*}_{ghrs} = \bar X_{gh}\bar X_{rs} + \bar X_{gr}\bar X_{hs} + \bar X_{gs}\bar X_{hr},$$

with the $5\times 2$ matrices (rows indexed by the index patterns four-of-a-kind, three-of-a-kind, two pairs, one pair, all distinct)

$$A = \begin{pmatrix} 0 & 1\\ 0 & -\frac{1}{n-1}\\ \frac{n}{n-1} & -\frac{1}{n-1}\\ -\frac{n}{(n-1)(n-2)} & \frac{2}{(n-1)(n-2)}\\ \frac{3n}{(n-1)(n-2)(n-3)} & -\frac{6}{(n-1)(n-2)(n-3)}\end{pmatrix},\qquad B = \begin{pmatrix}0&1\\0&-4\\1&-3\\-2&12\\1&-6\end{pmatrix}.$$

**Lemma.** For $n \ge 4$ and genes $g,h,r,s$,
$$\mathbb{E}[\tilde\beta_g\tilde\beta_h\tilde\beta_r\tilde\beta_s] = \begin{pmatrix}\mu_2^2 & \mu_4\end{pmatrix} A^{\top}B \begin{pmatrix}\bar X^{*}_{ghrs}/n^2\\ \bar X_{ghrs}/n^3\end{pmatrix}.$$
In particular $\operatorname{cov}(\tilde\beta_g^2,\tilde\beta_h^2)$ follows by taking $(g,g,h,h)$ and subtracting $\mathbb{E}\tilde\beta_g^2\,\mathbb{E}\tilde\beta_h^2$.

## Expansion

For fourth moments, the five permutation moments $\mathbb{E}\tilde Y_i^4,\ \mathbb{E}\tilde Y_i^3\tilde Y_j,\ \mathbb{E}\tilde Y_i^2\tilde Y_j^2,\ \mathbb{E}\tilde Y_i^2\tilde Y_j\tilde Y_k,\ \mathbb{E}\tilde Y_i\tilde Y_j\tilde Y_k\tilde Y_\ell$ over distinct indices are linear in $(\mu_2^2,\mu_4)$ (matrix $A$), obtained by rewriting sums over distinct indices as unrestricted sums, most of which vanish by centering. The matching sums of products of $X$'s are linear in $(\bar X^{*}/n^2, \bar X/n^3)$ (matrix $B$). Only $O(1)$ moments of $Y$ and pairwise and fourfold cross-moments of $X$ are needed, and the formulas were checked against full enumeration on a small data set.

## Sources

- Larson JL, Owen AB. Moment based gene set tests. *BMC Bioinformatics* 16:132 (2015), Methods: Lemma 2, Corollary 2. <https://doi.org/10.1186/s12859-015-0571-7>. PMCID: PMC4419444.
