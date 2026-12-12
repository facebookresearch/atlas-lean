# Golan-Lander-Rosset phenotype-correlation genotype-correlation regression

Under ascertained case-control sampling from a liability-threshold model, the expected product of standardized phenotypes of two individuals is, to first order in their genotype correlation, an explicit multiple of liability-scale heritability; this identity underlies PCGC regression.

Let two individuals have liabilities that are bivariate normal with unit variances and correlation $h_l^2G_{ij}$, disease occur when liability exceeds $t$ with population prevalence $K=1-\Phi(t)\in(0,1)$, let cases and controls be sampled independently given status with case fraction $P\in(0,1)$ (case weight $P/K$, control weight $(1-P)/(1-K)$), and let $y_i=(d_i-P)/\sqrt{P(1-P)}$ be standardized status.

**Theorem (Golan, Lander and Rosset, 2014).** Under the hypotheses above, as $G_{ij}\to0$,

$$
\mathbb{E}[y_iy_j]=h_l^2\,G_{ij}\,\frac{P(1-P)\,\varphi(t)^2}{K^2(1-K)^2}+O(G_{ij}^2),
$$

where $\varphi$ is the standard normal density. PCGC regression estimates $h_l^2$ by the least-squares slope of $y_iy_j$ on $G_{ij}$ over pairs divided by this factor; its consistency needs additional design conditions (nonvanishing variation of $G_{ij}$ and a law of large numbers over dependent pairs) that are not claimed here.

## Depends on

None.

## Proof depends on

- [Haseman–Elston estimator](../../greml-and-haseman-elston-estimation-of-snp-herit/he-estimate.md)
- [Dempster–Lerner conversion from the observed to the liability scale](../../ld-score-regression-and-summary-statistics/liability-scale-heritability-from-ld-score-regre/h2-eq-pop-liability-factor-mul.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Liability-threshold model under ascertained sampling.
2. Expected phenotype products for pairs of individuals.
3. Regression estimator and its consistency.

## Sources

- [D. Golan, E. S. Lander and S. Rosset, *Measuring missing heritability: inferring the contribution of common variants*, Proceedings of the National Academy of Sciences USA 111 (2014), E5272-E5281](https://doi.org/10.1073/pnas.1419064111)
