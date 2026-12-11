# Natural selection, Fisher's theorem and the Price equation

## Haploid selection

- [Mean fitness of a population](mean-fitness.md)
- [Variance of fitness](fitness-variance.md)
- [One generation of haploid selection](select.md)
- [Fisher's fundamental theorem of natural selection](mean-fitness-select-sub.md)
- [Positivity of mean fitness on the simplex](mean-fitness-pos.md)
- [Mean fitness never decreases under haploid selection](mean-fitness-le-mean-fitness-select.md)
- [Haploid selection preserves nonnegative frequencies](select-nonneg.md)
- [Haploid selection preserves total frequency one](sum-select.md)

## Diploid viability selection under Hardy–Weinberg proportions

- [Marginal fitness of an allele](marginal-fitness.md)
- [Marginal fitness for symmetric genotype fitnesses](marginal-fitness-of-symm.md)
- [Diploid mean fitness under Hardy–Weinberg proportions](diploid-mean-fitness.md)
- [One generation of diploid viability selection](diploid-select.md)
- [Positivity of diploid mean fitness](diploid-mean-fitness-pos.md)
- [Diploid selection preserves nonnegative allele frequencies](diploid-select-nonneg.md)
- [Diploid selection preserves total allele frequency one](sum-diploid-select.md)

## The Price equation

- [Price equation](price.md)

## The multilevel Price equation

- [Law of total covariance for a nested finite population](cov-eq-between-add-within.md)
- [Multilevel Price equation](multilevel-price.md)

## Mean-fitness counterexample

- [An example where the change in mean fitness differs from the additive variance](change-in-mean-fitness-differs-from-additive-variance.md)

## Selection in stages and the cost of substitution

- [Successive viability selection stages compose multiplicatively](successive-viability-selection-stages-compose-mu.md)
- [Cost of a gene substitution under haploid selection](cost-of-a-gene-substitution-under-haploid-selection.md)

## Two-locus selection and recombination

- [Diploid two-locus viability selection followed by meiosis](two-locus-viability-selection-with-recombination.md)
- [A uniform weak-selection bound on two-locus linkage disequilibrium](two-locus-ld-contraction-under-weak-selection.md)

- [Quasi-linkage equilibrium dynamics of allele frequencies under weak selection](quasi-linkage-equilibrium-under-weak-selection.md)
- [Two-locus quasi-linkage equilibrium approximation](two-locus-quasi-linkage-equilibrium-approximatio.md)

## Fisher's fundamental theorem with the additive genetic variance (diploid, one locus)

- [Domain of the diploid viability-selection model](is-diploid-model.md)
- [Mean genotypic value in fitness](mean-value-eq-diploid-mean-fitness.md)
- [Marginal fitness as mean fitness plus average effect](marginal-fitness-eq-add-avg-effect.md)
- [Allele-frequency change under diploid selection](diploid-select-sub-eq.md)
- [Fisher's fundamental theorem with the additive genetic variance](two-mul-sum-avg-effect-mul-diploid-selec.md)
- [Total change in mean fitness under diploid selection](diploid-mean-fitness-diploid-select-sub.md)
- [Total change in mean fitness without dominance](diploid-mean-fitness-diploid-select-sub-2.md)

## Further topics

- [Fisher-information form of the fundamental theorem](fisher-information-form-of-the-fundamental-theorem/README.md)
- [Symmetries of selection processes](symmetries-of-selection-processes/README.md)
- [Price equation and fundamental theorem with stochastic reproductive value](price-equation-and-fundamental-theorem-with-stochastic-reproductive-value.md)
- [Two-locus selection with mutation in changing environments](two-locus-selection-with-mutation-in-changing-environments/README.md)

## The former substitution cost node

[Cost of a gene substitution under haploid selection](cost-of-a-gene-substitution-under-haploid-selection.md) replaces a planned node of this folder that proposed the following, stated by that node and not by Haldane. For haploid selection with fitnesses $1$ and $1-s$, $0 < s < 1$, mean fitness $\bar w_t=1-s(1-p_t)$ and load $L_t=1-\bar w_t$, where $p_t$ is the frequency of the type with fitness $1$, $0 < p_0 < 1$, and $p_{t+1}=p_t/\bar w_t$, the node proposed that $\sum_{t\ge0}-\log\bar w_t=\log(1/p_0)$ and $(1-s)\log(1/p_0)\le\sum_{t\ge0}L_t\le\log(1/p_0)$, so that approximating the cumulative load by $\log(1/p_0)$ would have relative error at most $s$. For a deterministic abundance with $Z_{t+1}=R_t\bar w_tZ_t$ and baseline multipliers $R_t>0$ the same for both types, it proposed that $\log(Z_T/Z_0)=\sum_{t=0}^{T-1}\log R_t-\log(p_T/p_0)$ for every $T\ge0$, so that $Z_T\ge Z_0$ exactly when $\sum_{t=0}^{T-1}\log R_t\ge\log(p_T/p_0)$.

## Sources

J. B. S. Haldane, "The cost of natural selection", *Journal of Genetics* 55 (1957), 511–524, [doi:10.1007/BF02984069](https://doi.org/10.1007/BF02984069): cited by the former node as background only.
