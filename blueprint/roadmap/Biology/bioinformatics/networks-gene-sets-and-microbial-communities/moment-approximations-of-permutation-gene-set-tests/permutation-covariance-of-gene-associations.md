# Permutation covariance of gene associations

When the target variable of an expression experiment is shuffled at random, the association of each gene with it becomes a random quantity. This page asks for the mean of one permuted association. It also asks for the covariance and the correlation of the permuted associations of two genes.

**Setting.** An experiment has $n$ subjects, expression values $X_{gi}$ for genes $g$ and subjects $i$, and a target variable $Y_i$ (treatment or phenotype), each centered: $\sum_i Y_i = \sum_i X_{gi} = 0$. The association of gene $g$ with $Y$ is $\hat\beta_g = \frac1n\sum_{i=1}^n X_{gi}Y_i$. Let $\pi$ be a uniform random permutation of $\{1,\dots,n\}$, equal to each of the $n!$ permutations with probability $1/n!$. Permuting $Y$ uniformly at random (with $X, Y$ fixed) gives $\tilde Y_i = Y_{\pi(i)}$ and $\tilde\beta_g = \frac1n\sum_{i=1}^n X_{gi}\tilde Y_i$. Means, variances, covariances and correlations of permuted quantities are taken over $\pi$ with $X$ and $Y$ held fixed. The correlation of $\tilde\beta_g$ and $\tilde\beta_h$ is $\operatorname{cov}(\tilde\beta_g,\tilde\beta_h)/\sqrt{\operatorname{var}(\tilde\beta_g)\operatorname{var}(\tilde\beta_h)}$, defined when both variances are positive. Write

$$\mu_2 = \tfrac1n\textstyle\sum_i Y_i^2,\quad \bar X_{gh} = \tfrac1n\sum_i X_{gi}X_{hi}.$$

The sample correlation of genes $g$ and $h$ is $\bar X_{gh}/\sqrt{\bar X_{gg}\bar X_{hh}}$, defined when $\bar X_{gg}$ and $\bar X_{hh}$ are positive.

**Lemma.** For $n\ge 2$ and genes $g$ and $h$, $\mathbb{E}\tilde\beta_g = 0$ and
$$\mathbb{E}[\tilde\beta_g\tilde\beta_h] = \operatorname{cov}(\tilde\beta_g,\tilde\beta_h) = \frac{\mu_2\,\bar X_{gh}}{n-1}.$$
If moreover $\mu_2$, $\bar X_{gg}$ and $\bar X_{hh}$ are all positive, then under permutation the correlation of $\tilde\beta_g$ and $\tilde\beta_h$ equals the sample correlation of genes $g$ and $h$.

## Expansion

Under a uniform permutation $\mathbb{E}[\tilde Y_i\tilde Y_{i'}] = \mu_2$ if $i = i'$ and $-\mu_2/(n-1)$ otherwise, because $\sum_i Y_i = 0$; summing against $X_{gi}X_{hi'}$ and using $\sum_i X_{gi} = 0$ leaves $\frac{n}{n-1}\mu_2\sum_i X_{gi}X_{hi}$. Taking $h = g$ gives $\operatorname{var}(\tilde\beta_g) = \mu_2\bar X_{gg}/(n-1)$, which is positive exactly when $\mu_2$ and $\bar X_{gg}$ are positive, and the factor $\mu_2/(n-1)$ then cancels in the correlation.

## Sources

- Larson JL, Owen AB. Moment based gene set tests. *BMC Bioinformatics* 16:132 (2015), Methods: Lemma 1, Corollary 1. <https://doi.org/10.1186/s12859-015-0571-7>. PMCID: PMC4419444.
