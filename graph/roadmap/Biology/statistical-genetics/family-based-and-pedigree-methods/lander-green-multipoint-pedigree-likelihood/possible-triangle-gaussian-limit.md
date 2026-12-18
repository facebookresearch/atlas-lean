# Gaussian projection limit for the possible-triangle statistic

Use the [restricted likelihood test](possible-triangle-likelihood-test.md) with independent, identically distributed marker observations in a finite outcome space. Write $w_i(y)$ for the conditional probability of outcome $y$ given sharing count $i$. With $m_2=1-m_0-m_1$, set $p_m(y)=\sum_{i=0}^2m_i w_i(y)$. Omit outcomes impossible under all three counts.

Suppose the true law is $p_q$ at the no-linkage point $q=(1/4,1/2,1/4)$. Assume the per-pair [Fisher information](../../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/likelihood-inference-with-a-vector-parameter/fisher-information.md) $I$ in the two coordinates $(m_0,m_1)$ is positive definite. Thus, writing $s(y)=\nabla_m\log p_m(y)|_{m=q}$ in those coordinates,

$$
I=\sum_y p_q(y) s(y)s(y)^{\mathsf T}.
$$

Let $C$ be the cone spanned by $(-1,0)$ and $(-1,-2)$, the directions along the two sides of the possible triangle from the null vertex. Let $Z$ have the centered bivariate normal law with identity covariance. As $N\to\infty$,

$$
D_N\ \xrightarrow{d}\ \|Z\|^2-\inf_{u\in I^{1/2}C}\|Z-u\|^2,
$$

where $I^{1/2}$ is the positive square root and the norm is Euclidean.

## Depends on

- [Restricted likelihood test for affected sib pairs](possible-triangle-likelihood-test.md)
- [Vertices of the possible triangle](possible-triangle-vertices.md)
- [Fisher information operator](../../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/likelihood-inference-with-a-vector-parameter/fisher-information.md)

## Proof depends on

- [Multivariate central limit theorem](../../../../Probability/central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-inv-sqrt-smul-su.md)

## Sources

- P. Holmans, [*Asymptotic properties of affected-sib-pair linkage analysis*](https://pmc.ncbi.nlm.nih.gov/articles/PMC1682211/), Am. J. Hum. Genet. 52 (1993), pp. 363 and 367, marker probabilities and multinomial sampling; Appendix B, p. 372, quadratic expansion, transformed triangle, minimum-distance expression and Fig. B1 under no linkage. The cone describes the two sides through the null in that figure.
