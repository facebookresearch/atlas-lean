# Conditional-on-parental-genotypes likelihood

For affected children with genotyped parents, the likelihood of the child's genotype given parental genotypes depends only on genotype relative risks, giving stratification-robust estimation; the TDT is its score test.

Let affected children have genotypes $C$ at a biallelic locus with parental genotypes $(M,F)$, let $\psi_1,\psi_2$ be genotype relative risks for one and two copies relative to none, and assume Mendelian transmission and no maternal or imprinting effects.

**Theorem (Schaid and Sommer, 1993).** Under the hypotheses above the conditional likelihood is

$$
L(\psi)=\prod_{\text{triads}}\frac{\psi_{C}\,\Pr(C\mid M,F)}{\sum_{c}\psi_{c}\,\Pr(c\mid M,F)},\qquad \psi_0=1,
$$

free of population allele frequencies; its score test under the multiplicative model $\psi_2=\psi_1^2$ is the transmission/disequilibrium test.

## Depends on

None.

## Proof depends on

- [Validity of the one-sided TDT](../../family-based-and-pedigree-methods/transmission-disequilibrium-test/is-valid-pvalue-tdt-pvalue.md)
- [Prentice–Pyke: prospective logistic analysis of case–control data](../../../epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/prentice-pyke-prospective-logistic-analysis-of-case-control-data.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Conditional offspring genotype distribution given parents.
2. Relative-risk parametrization and likelihood.
3. Score test and relation to the TDT.

## Sources

- D. J. Schaid and S. S. Sommer, *Genotype relative risks: methods for design and analysis of candidate-gene association studies*, American Journal of Human Genetics 53 (1993), 1114-1126.
- [D. Siegmund and B. Yakir, The Statistics of Gene Mapping, Springer (2007)](https://doi.org/10.1007/978-0-387-49686-3)
