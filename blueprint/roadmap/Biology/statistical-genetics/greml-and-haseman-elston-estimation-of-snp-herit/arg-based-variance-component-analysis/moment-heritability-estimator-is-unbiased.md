# Moment heritability estimator is unbiased

This page is about the closed-form method-of-moments estimator of heritability for one genetic variance component. It is used in variance component analysis with a local relationship matrix built from an ancestral recombination graph. The question is when the mean of this estimator equals the heritability.

Let $y \in \mathbb R^n$ be a phenotype standardised to unit variance. Let $R$ be a symmetric positive semidefinite $n \times n$ genetic relationship matrix normalised so that $\operatorname{tr} R = n$, for example a local relationship matrix built from mutations of an ancestral recombination graph in a gene region. Write $I_n$ for the $n \times n$ identity matrix. The single-component model is $\mathbb E[y] = 0$, $\operatorname{Cov}(y) = \sigma_g^2 R + (1 - \sigma_g^2) I_n$. In this model the parameter $\sigma_g^2$ is the genetic variance, which is the narrow-sense heritability because the phenotype has unit variance. The method-of-moments (randomized Haseman–Elston) estimator is

$$\tilde\sigma_g^2 = \frac{y^\top (R - I_n)\,y}{\operatorname{tr}(R^2) - n}.$$

**Theorem.** Under the single-component model $\mathbb E[y] = 0$, $\operatorname{Cov}(y) = \sigma_g^2 R + (1 - \sigma_g^2) I_n$, the method-of-moments (randomized Haseman–Elston) estimator $\tilde\sigma_g^2$ is unbiased for $\sigma_g^2$ whenever $\operatorname{tr}(R^2) > n$, that is, whenever $R \ne I_n$.

## Depends on

- [GREML covariance matrix](../greml-cov.md): the single-component covariance $\sigma_g^2 R + (1-\sigma_g^2) I_n$

## Proof depends on

- [Expected output quadratic form equals a trace](../../../../InformationTheory/channel-coding/gaussian-mimo-channel/log-determinant-converse-for-the-linear-gaussian/integral-output-quadratic-eq-trace.md): $\mathbb E[y^\top A y] = \operatorname{tr}(A\operatorname{Cov}(y))$ for unbiasedness

## Expansion

For any symmetric $A$, $\mathbb E[y^\top A y] = \operatorname{tr}(A\,\operatorname{Cov}(y))$. With $A = R - I$ and $\operatorname{tr} R = n$, $\operatorname{tr}((R - I)R) = \operatorname{tr}(R^2) - n$ and $\operatorname{tr}(R - I) = 0$, so $\mathbb E[y^\top(R - I)y] = \sigma_g^2(\operatorname{tr}(R^2) - n)$. Let $\lambda_1 \ge \dots \ge \lambda_n \ge 0$ be the eigenvalues of $R$. Since these eigenvalues have mean $1$, $\operatorname{tr}(R^2) - n = \sum_i (\lambda_i - 1)^2 \ge 0$ with equality only for $R = I$.

## Sources

- J. Zhu et al., "Leveraging ancestral recombination graphs for scalable mixed-model analysis of complex traits", Cell Genomics (2026), <https://doi.org/10.1016/j.xgen.2025.101072> (PMC12903391), STAR Methods, "Efficient ARG-based variance component association testing", Equation 2.
