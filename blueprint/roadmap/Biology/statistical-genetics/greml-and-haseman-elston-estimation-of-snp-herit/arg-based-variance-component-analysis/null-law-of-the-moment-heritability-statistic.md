# Null law of the moment heritability statistic

This page is about the distribution of the quadratic form in the numerator of the single-component moment estimator of heritability when the phenotype has no genetic variance. This distribution is used to test whether a local genetic relationship matrix explains phenotypic variance.

Let $y \in \mathbb R^n$ be a phenotype standardised to unit variance and let $R$ be a symmetric positive semidefinite $n \times n$ genetic relationship matrix normalised so that $\operatorname{tr} R = n$, where $\operatorname{tr}$ is the trace (for example a local relationship matrix built from mutations of an ancestral recombination graph in a gene region). Let $I_n$ be the $n \times n$ identity matrix. Let $\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_n$ be the eigenvalues of $R$, listed with multiplicity in decreasing order, so that $\lambda_i$ is the $i$-th largest eigenvalue for $i = 1, \dots, n$ and $\lambda_n$ is the smallest. They are real because $R$ is symmetric, and $\lambda_n \ge 0$ because $R$ is positive semidefinite. Under the single-component model $\mathbb E[y] = 0$, $\operatorname{Cov}(y) = \sigma_g^2 R + (1 - \sigma_g^2) I_n$, where $\sigma_g^2$ is the genetic variance, the method-of-moments (randomized Haseman–Elston) estimator of $\sigma_g^2$ is
$$\tilde\sigma_g^2 = \frac{y^\top (R - I_n)\,y}{\operatorname{tr}(R^2) - n}.$$
The null hypothesis $H_0 : \sigma_g^2 = 0$ is the hypothesis that the genetic variance is zero, so that under the single-component model $\operatorname{Cov}(y) = I_n$. $\mathcal N(0, I_n)$ is the Gaussian law on $\mathbb R^n$ with mean $0$ and covariance $I_n$. $\overset{d}{=}$ means equality in distribution.

**Theorem.** Let $\tilde\sigma_g^2$ be the estimator above. Under the null hypothesis $H_0 : \sigma_g^2 = 0$ with Gaussian $y \sim \mathcal N(0, I_n)$, the random part $T = y^\top R\,y$ of its numerator has the weighted chi-square law
$$T \overset{d}{=} \sum_{i=1}^n \lambda_i\, \chi^2_{1,i},$$
where $\lambda_1 \ge \dots \ge \lambda_n \ge 0$ are the eigenvalues of $R$ and the $\chi^2_{1,i}$ are independent chi-square variables with one degree of freedom.

## Depends on

- [GREML covariance matrix](../greml-cov.md): the single-component covariance $\sigma_g^2 R + (1-\sigma_g^2) I_n$
- [A standard Gaussian quadratic form has a weighted chi-square law](../../association-tests/skat-variance-component-test/std-gaussian-map-inner-eq-weighted-chi-s.md): the null law of $T$

## Proof depends on

None.

## Expansion

For the null law, rotate $y$ by the orthogonal eigenvector matrix of $R$. The standard Gaussian is rotation invariant. The number of nonzero $\lambda_i$ is at most the number of variants in the region, and this is usually too small for a normal approximation. So Zhu et al. (ARG-RHE) estimate the top $L$ eigenvalues by randomized SVD with genealogy-based matrix products. They approximate the tail by $\sum_{i \le L}\lambda_i \chi^2_{1,i} + a\chi^2_d$, where the scalars $a$ and $d$ match the first two null moments of $T$, and they refine small $p$-values by a saddle-point approximation. $\operatorname{tr}(R^2)$ is obtained by Hutchinson's estimator.

## Sources

- J. Zhu et al., "Leveraging ancestral recombination graphs for scalable mixed-model analysis of complex traits", Cell Genomics (2026), <https://doi.org/10.1016/j.xgen.2025.101072> (PMC12903391), STAR Methods, "Efficient ARG-based variance component association testing", Equation 3.
