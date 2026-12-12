# Log-linear model for case-parent triads

For case-parent triads, conditioning on parental mating type gives a multinomial likelihood in which offspring and maternal genotype relative risks enter log-linearly, giving identifiable tests robust to stratification.

Let independent case-parent triads be genotyped at a biallelic locus and assume that disease risk factorizes as $\Pr(D\mid C,M)\propto R_CS_M$ with offspring relative risks $R_0=1,R_1,R_2>0$ and maternal relative risks $S_0=1,S_1,S_2>0$ (no imprinting, no other interactions), Mendelian transmission, mating-type symmetry (exchangeability of maternal and paternal genotypes in the population), and that every unordered mating type has positive probability, so that the log-linear design has full column rank; let $\mu_m$ be parameters of the unordered mating-type strata.

**Theorem (Weinberg, Wilcox and Lie, 1998).** Under the hypotheses above, for every Mendelian-compatible cell ($\Pr(C\mid M,F)>0$) the expected count of triads with mother, father and child genotypes $(M,F,C)$ satisfies

$$
\log\mathbb{E}\,n_{MFC}=\mu_{\mathrm{mt}(M,F)}+\log\Pr(C\mid M,F)+\beta_1\mathbb{1}\{C=1\}+\beta_2\mathbb{1}\{C=2\}+\alpha_1\mathbb{1}\{M=1\}+\alpha_2\mathbb{1}\{M=2\},
$$

with $\beta_k=\log R_k$ and $\alpha_k=\log S_k$ identifiable, so Poisson regression yields likelihood ratio tests of offspring and maternal effects robust to population stratification. Conditioning instead on ordered parental genotypes would cancel the maternal effect.

## Depends on

None.

## Proof depends on

- [Validity of the one-sided TDT](../../family-based-and-pedigree-methods/transmission-disequilibrium-test/is-valid-pvalue-tdt-pvalue.md)
- [Prentice–Pyke: prospective logistic analysis of case–control data](../../../epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/prentice-pyke-prospective-logistic-analysis-of-case-control-data.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Mating types and offspring genotype distribution.
2. Log-linear relative-risk parametrization.
3. Identifiability and robustness to stratification.

## Sources

- [C. R. Weinberg, A. J. Wilcox and R. T. Lie, *A log-linear approach to case-parent-triad data: assessing effects of disease genes that act either directly or through maternal effects and that may be subject to parental imprinting*, American Journal of Human Genetics 62 (1998), 969-978](https://doi.org/10.1086/301802)
