# Holmans' triangle inequalities for affected sib pairs

Consider the [one-locus model](affected-sib-pair-sharing-model.md) with random mating and Hardy–Weinberg proportions. Allow arbitrary penetrances and assume a positive probability that both sibs are affected. For $i=0,1,2$, let $z_i$ be the probability that the pair shares $i$ parental copies identical by descent at the susceptibility locus, conditional on both being affected. Then

$$
z_1\le \tfrac12,\qquad 2z_0\le z_1.
$$

## Proof outline

Group the [penetrance sums](affected-sib-pair-penetrance-formula.md) by the two parental sharing indicators. For fixed paternal alleles $i,j$ and maternal alleles $k,l$, average over the label swaps within each parent. In the comparison of sharing neither or both copies against sharing exactly one, the sign is given by the square

$$
(f_{ik}+f_{jl}-f_{il}-f_{jk})^2,
$$

where $f_{ik}=f(i,k)$. This gives $z_0+z_2\ge z_1$ and hence the first bound.

For sharing only the paternal copy versus sharing neither, the corresponding difference has the sign of the average of $(f_{ik}-f_{jk})(f_{il}-f_{jl})$. Given $i,j$, the maternal alleles are independent with the same law, so this average is a square. Interchanging the parental roles gives the other comparison. Each of the two ways of sharing exactly one copy therefore contributes at least $z_0$. Here the averaging is over independent alleles; the products need not be nonnegative for every mating type.

## Depends on

- [Affected sib pairs at one susceptibility locus](affected-sib-pair-sharing-model.md)
- [Hardy–Weinberg proportions](../../../population-genetics/hardy-weinberg-law/offspring-apply.md)

## Proof depends on

- [From penetrances to the affected-pair sharing probabilities](affected-sib-pair-penetrance-formula.md)

## Sources

- S. Dudoit and T. P. Speed, [*Triangle constraints for sib-pair identity by descent probabilities under a general multilocus model for disease susceptibility*](https://statistics.berkeley.edu/sites/default/files/tech-reports/527.pdf#page=14), Berkeley Statistics Technical Report 527 (July 1998), §1, p. 2; §4, the random-mating case following (7)–(8), Table 6 and the contrasts on pp. 14–15; §6.3.1, p. 31. The proof outline averages the contrasts instead of imposing the pointwise sign assumption M1 of Proposition 3. Locators refer to this open version of the [1999 chapter](https://doi.org/10.1007/978-1-4757-3103-3_10) (not read; unverified).
- P. Holmans, [*Asymptotic properties of affected-sib-pair linkage analysis*](https://pmc.ncbi.nlm.nih.gov/articles/PMC1682211/), Am. J. Hum. Genet. 52 (1993), pp. 364–365, Fig. 1 and the argument using recurrence risks.
