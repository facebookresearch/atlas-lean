# Zero-inflated Poisson factor model for microbiome read counts

Consider read counts $A_{ij} \in \mathbb N_0$ of $m$ taxa in $n$ samples. The **zero-inflated Poisson factor analysis (ZIPFA)** model of rank $K < \min(n, m)$ has parameters: scores $U = (u_{ik}) \in \mathbb R^{n \times K}$, loadings $V = (v_{jk}) \in \mathbb R^{m \times K}$, fixed positive offsets $N_1, \dots, N_n$ (the relative library sizes of the samples), and a shape parameter $\tau > 0$ shared by all entries. With

$$\ln \lambda_{ij} = \sum_{k=1}^{K} u_{ik} v_{jk}, \qquad \operatorname{logit}(p_{ij}) = -\tau \ln \lambda_{ij},$$

so that $\Lambda = (\ln\lambda_{ij}) = U V^{\top}$, the law of the count array makes the entries independent with

$$A_{ij} \sim \begin{cases} 0, & \text{with probability } p_{ij},\\ \mathrm{Poisson}(N_i \lambda_{ij}), & \text{with probability } 1 - p_{ij},\end{cases}$$

where $\mathrm{Poisson}(\mu)$ is the [Poisson law](../../../../../Probability/central-limit-theorems/poisson-limit-theorem/poisson-prob-measure.md) of mean $\mu$.

## Related topics

- [Log odds zero Prob](../../zero-inflated-poisson-factor-analysis/log-odds-zero-prob.md): the structural-zero log odds are $-\tau \ln \lambda_{ij}$.
- [ZIPFA likelihood](../../zero-inflated-poisson-factor-analysis/count-law-real-singleton.md): an array $a$ has probability $\prod_{i,j} \bigl\{ p_{ij}\, \mathbf 1[a_{ij} = 0] + (1 - p_{ij})\, (N_i \lambda_{ij})^{a_{ij}} e^{-N_i \lambda_{ij}} / a_{ij}! \bigr\}$.

## Sources

- T. Xu, R. T. Demmer and G. Li, "Zero-inflated Poisson factor model with application to microbiome read counts", Biometrics (2020), Section 2.1 (model setup) and Equation 1 (likelihood), <https://doi.org/10.1111/biom.13272> (PMC7594114).
