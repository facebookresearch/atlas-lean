# Null law of the heritability test statistic

This page is about testing whether a local genetic relationship matrix explains any phenotypic variance, as in ARG-based variance component association testing. The question is the distribution of the random part of the numerator of the moment estimator of heritability when there is no genetic variance and the phenotype is Gaussian.

Let $y \in \mathbb R^n$ be a phenotype standardised to unit variance. Let $R$ be a symmetric positive semidefinite $n \times n$ genetic relationship matrix normalised so that $\operatorname{tr} R = n$, for example a local relationship matrix built from mutations of an ancestral recombination graph in a gene region. Let $\lambda_1 \ge \dots \ge \lambda_n \ge 0$ be the eigenvalues of $R$ in decreasing order, so $\lambda_i$ is the $i$-th largest eigenvalue of $R$ for $i = 1, \dots, n$. Write $I_n$ for the $n \times n$ identity matrix. The single-component model is $\mathbb E[y] = 0$, $\operatorname{Cov}(y) = \sigma_g^2 R + (1 - \sigma_g^2) I_n$, where $\sigma_g^2$ is the genetic variance. The method-of-moments (randomized Haseman–Elston) estimator of $\sigma_g^2$ is

$$\tilde\sigma_g^2 = \frac{y^\top (R - I_n)\,y}{\operatorname{tr}(R^2) - n}.$$

The null hypothesis $H_0$ is the hypothesis that the genetic variance is zero, $\sigma_g^2 = 0$. Under $H_0$, $\operatorname{Cov}(y) = I_n$. Write $\mathcal N(0, I_n)$ for the standard Gaussian law on $\mathbb R^n$. Write $\overset{d}{=}$ for equality in distribution. Write $\chi^2_{1,1}, \dots, \chi^2_{1,n}$ for independent chi-square variables with one degree of freedom.

**Theorem.** Let $\tilde\sigma_g^2$ be the estimator above. Under the null hypothesis $H_0 : \sigma_g^2 = 0$ with Gaussian $y \sim \mathcal N(0, I_n)$, the random part $T = y^\top R\,y$ of its numerator has the weighted chi-square law
$$T \overset{d}{=} \sum_{i=1}^n \lambda_i\, \chi^2_{1,i},$$
where $\lambda_1 \ge \dots \ge \lambda_n \ge 0$ are the eigenvalues of $R$ and the $\chi^2_{1,i}$ are independent chi-square variables with one degree of freedom.

$T$ is the same quadratic form as the variance-component score statistic of SKAT, with variant weights given by the construction of $R$.

## Depends on

- [GREML covariance matrix](../greml-cov.md): the single-component covariance $\sigma_g^2 R + (1-\sigma_g^2) I_n$
- [A standard Gaussian quadratic form has a weighted chi-square law](../../association-tests/skat-variance-component-test/std-gaussian-map-inner-eq-weighted-chi-s.md): the null law of $T$
- [SKAT variance-component score statistic](../../association-tests/skat-variance-component-test/skat-q.md): the identification of $T$ with the SKAT statistic

## Proof depends on

None.

## Expansion

For the null law, rotate $y$ by the orthogonal eigenvector matrix of $R$. The standard Gaussian is rotation invariant. The number of nonzero $\lambda_i$ is at most the number of variants in the region, which is usually too small for a normal approximation. So Zhu et al. (ARG-RHE) estimate the top $L$ eigenvalues by randomized SVD with genealogy-based matrix products. They approximate the tail by $\sum_{i \le L}\lambda_i \chi^2_{1,i} + a\chi^2_d$, where the scalars $a$ and $d$ give a moment-matched remainder, and they refine small $p$-values by a saddle-point approximation. $\operatorname{tr}(R^2)$ is obtained by Hutchinson's estimator. Applied to an ARG of 337,464 UK Biobank individuals and 52 blood traits, the test recovered gene-level associations missed by imputation-based tests.

## Sources

- J. Zhu et al., "Leveraging ancestral recombination graphs for scalable mixed-model analysis of complex traits", Cell Genomics (2026), <https://doi.org/10.1016/j.xgen.2025.101072> (PMC12903391), STAR Methods, "Efficient ARG-based variance component association testing", Equation 3.
