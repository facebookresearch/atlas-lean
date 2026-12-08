# Chi-square law of the LD contrast test

This page concerns a case–control test for interaction between two SNPs. It compares the composite linkage disequilibrium of the pair in cases with that in controls, and asks which distribution the standardized squared difference follows when the two groups have the same linkage disequilibrium.

**Setting.** For biallelic loci $A,B$ with allele frequencies $p(A)$, $p(B)$, the composite LD is

$$\mathrm{CLD}=p_{AB}+p_{A/B}-2p(A)p(B),$$

which sums the frequency of $A$ and $B$ on the same gamete ($p_{AB}$) and on the two different gametes of an individual ($p_{A/B}$). Write $\widehat{\mathrm{CLD}}_{\text{case}}$ and $\widehat{\mathrm{CLD}}_{\text{control}}$ for the estimates of $\mathrm{CLD}$ from the case sample and from the control sample, and $\operatorname{Var}\widehat{\mathrm{CLD}}_{\text{case}}$, $\operatorname{Var}\widehat{\mathrm{CLD}}_{\text{control}}$ for their variances. $\chi^2_1$ is the chi-square distribution with one degree of freedom.

**Theorem.** For a pair of SNPs, with $\widehat{\mathrm{CLD}}$ estimated separately in independent case and control samples,
$$\chi^2=\frac{\big(\widehat{\mathrm{CLD}}_{\text{case}}-\widehat{\mathrm{CLD}}_{\text{control}}\big)^2}{\operatorname{Var}\widehat{\mathrm{CLD}}_{\text{case}}+\operatorname{Var}\widehat{\mathrm{CLD}}_{\text{control}}}$$
is asymptotically $\chi^2_1$ under the null hypothesis of equal LD in cases and controls.

## Depends on

- [Composite LD as genotype correlation](composite-ld-as-genotype-correlation.md)
- [Chi-square distribution](../../../../Probability/distributions/continuous/chi-square-distribution/chi-square-measure.md)

## Proof depends on

- [Chi-square distribution](../../../../Probability/distributions/continuous/chi-square-distribution/chi-square-measure.md)

## Expansion

If the population is in linkage equilibrium and disease risk is a non-multiplicative (interacting) function of two loci, conditioning on disease status induces association between the loci among cases, while controls (for a rare disease) stay close to the population; a difference of LD is therefore evidence of interaction even between unlinked loci. Under the null, each sample CLD is asymptotically normal, so the standardized difference is asymptotically standard normal and its square is $\chi^2_1$.

## Sources

- Zhang S, Jiang W, Ma RC, Yu W, "Region-based interaction detection in genome-wide case-control studies" (2019), equation (5), section "LD contrast test for SNP interaction detection", <https://doi.org/10.1186/s12920-019-0583-7>, PMCID PMC6936067.
