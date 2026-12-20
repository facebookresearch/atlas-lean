# Asymptotic null law of the possible-triangle test

In the [restricted likelihood test](possible-triangle-likelihood-test.md), assume independent identically distributed pairs with a fixed finite marker observation model and the no-linkage sharing law $(1/4,1/2,1/4)$. Let $I=(I_{ij})_{i,j=0,1}$ be the positive definite [Fisher information](../../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/likelihood-inference-with-a-vector-parameter/fisher-information.md) of one pair at the null in coordinates $(m_0,m_1)$, with $m_2=1-m_0-m_1$. Define the angle $\alpha\in(0,\pi)$ by

$$
\cos\alpha=\frac{I_{00}+2I_{01}}
{\sqrt{I_{00}}\sqrt{I_{00}+4I_{01}+4I_{11}}}.
$$

As the number of pairs tends to infinity, twice the maximized natural log likelihood ratio $D_N$ converges in distribution to

$$
\left(\frac12-\frac{\alpha}{2\pi}\right)\delta_0
+\frac12\chi^2_1+\frac{\alpha}{2\pi}\chi^2_2,
$$

where $\delta_0$ is the point mass at zero and $\chi^2_k$ denotes the [chi-square law](../../../../Probability/distributions/continuous/chi-square-distribution/chi-square-measure.md) with $k$ degrees of freedom.

## Proof outline

In the [Gaussian limit](possible-triangle-gaussian-limit.md) the transformed wedge has angle $\alpha$. Projection onto its interior keeps both coordinates, projection onto a boundary ray retains one, and projection onto the vertex gives zero. The probabilities of these regions are $\alpha/(2\pi)$, $1/2$ and $1/2-\alpha/(2\pi)$, respectively.

## Depends on

- [Restricted likelihood test for affected sib pairs](possible-triangle-likelihood-test.md)
- [Fisher information operator](../../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/likelihood-inference-with-a-vector-parameter/fisher-information.md)
- [Chi-square distribution](../../../../Probability/distributions/continuous/chi-square-distribution/chi-square-measure.md)

## Proof depends on

- [Gaussian projection limit for the possible-triangle statistic](possible-triangle-gaussian-limit.md)

## Sources

- P. Holmans, [*Asymptotic properties of affected-sib-pair linkage analysis*](https://pmc.ncbi.nlm.nih.gov/articles/PMC1682211/), Am. J. Hum. Genet. 52 (1993), p. 367 and Appendix B, p. 372, no-linkage cases 1–3, Fig. B1, region probabilities and cosine formula.
