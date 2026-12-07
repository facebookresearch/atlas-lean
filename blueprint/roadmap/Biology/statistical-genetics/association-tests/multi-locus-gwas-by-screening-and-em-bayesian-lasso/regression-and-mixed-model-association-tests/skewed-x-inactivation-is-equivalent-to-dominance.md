# Skewed X-inactivation is equivalent to dominance

This page asks how skewed X-inactivation in females shows up in the regression model for an X-chromosomal SNP, and which term of that model captures it.

For a bi-allelic X-chromosomal SNP with alleles $r, R$, individuals fall into five genotype groups: females $rr, rR, RR$ and males $r, R$. Code sex $S = 0$ for females and $S = 1$ for males. The additive covariate $G_A$ counts copies of the non-baseline allele. Over the groups $(rr, rR, RR, r, R)$, it is for example $G_{A,R,I} = (0, \tfrac12, 1, 0, 1)^\top$ when $R$ is counted under X-inactivation (XCI). Let $G_D = (0,1,0,0,0)^\top$ indicate female heterozygotes, and let $G_S = G_A \times S$. For a binary or continuous trait $Y$, with link $g$ of a generalized linear model, fit

$$g(E[Y]) = \beta_0 + \beta_S S + \beta_A G_A + \beta_D G_D + \beta_{GS} G_S.$$

Under XCI, one of the two alleles of a female is silenced. Take the effects of $rr$ and $RR$ to be 0 and 1. Then the effect of a female $rR$ is 0 or 1, depending on which allele is silenced. The heterozygote effect is the average effect of the female $rR$ group. Under random XCI, both alleles are equally likely to be silenced, so the heterozygote effect is $1/2$. XCI is skewed when the silencing favours one allele.

**Proposition.** In this model, the dominance term $G_D$ absorbs skewed XCI, which is statistically indistinguishable from a heterozygote effect different from $1/2$.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. Chen, R. V. Craiu, L. J. Strug and L. Sun, "The X factor: A robust and powerful approach to X-chromosome-inclusive whole-genome association studies", Genetic Epidemiology 45 (2021), 694, <https://doi.org/10.1002/gepi.22422> (PMC9292551). Section 2.4.
