# The trend and allelic statistics from the two group means

Let $N\ge1$ subjects have allele counts $x_1,\dots,x_N\in\{0,1,2\}$ and case indicators $y_1,\dots,y_N\in\{0,1\}$. Let $R$ and $S$ be the numbers of cases and of controls, $\bar x$ the mean of all $x_i$, $\hat p=\bar x/2$ the [pooled allele frequency](../../polygenic-scores/genomic-prediction-from-summary-statistics/allele-freq.md) and $v=N^{-1}\sum_i(x_i-\bar x)^2$ the [pooled score variance](../../polygenic-scores/genomic-prediction-from-summary-statistics/score-var.md). If $R,S>0$, let $d=\bar x_1-\bar x_0$ be the difference of the means over the cases and over the controls. Let $T_C$ be the [Cochran–Armitage statistic](ca-stat.md) and $T_A$ the [allelic test statistic](../../polygenic-scores/genomic-prediction-from-summary-statistics/allelic-stat.md) of the table, both with the convention that a quotient with denominator $0$ is $0$.

1. If $R,S>0$ and $v>0$, then $T_C=\dfrac{d^2}{v\,(1/R+1/S)}$. In all other cases $T_C=0$.
2. If $R,S>0$ and $0<\hat p<1$, then $T_A=\dfrac{d^2}{2\hat p(1-\hat p)\,(1/R+1/S)}$. In all other cases $T_A=0$.
3. Put $\lambda=\dfrac v{2\hat p(1-\hat p)}$ if $0<\hat p<1$, and $\lambda=1$ otherwise. Then $T_A=\lambda\,T_C$ for every table with $N\ge1$.

Item 3 has no positivity assumption: it includes tables without cases or without controls, tables in which one allele is missing, and tables in which all subjects have the same allele count.

## Depends on

- [Cochran–Armitage statistic of the first N subjects](ca-stat.md)
- [Allelic test statistic](../../polygenic-scores/genomic-prediction-from-summary-statistics/allelic-stat.md)
- [Pooled allele frequency](../../polygenic-scores/genomic-prediction-from-summary-statistics/allele-freq.md) and [pooled genotype-score variance](../../polygenic-scores/genomic-prediction-from-summary-statistics/score-var.md)

## Proof depends on

- [Pearson's chi-squared statistic of a 2 × 2 table](../../polygenic-scores/genomic-prediction-from-summary-statistics/pearson2x2.md)

## Related results

- [Allelic versus trend test](../../polygenic-scores/genomic-prediction-from-summary-statistics/allelic-stat-mul-hwe-var.md), item 3 for tables with both groups, both alleles and a positive score variance

## Expansion

The proof inserts the group means into the two definitions. A formal proof can use the linked result for the regular tables and treat the other tables separately.

## Sources

- P. D. Sasieni, [*From genotypes to genes: doubling the sample size*](https://doi.org/10.2307/2533494), Biometrics 53 (1997), 1253–1261 (not read; unverified), for the comparison of the two tests, as background.

The formulas with these conventions and their proof are derived here.
