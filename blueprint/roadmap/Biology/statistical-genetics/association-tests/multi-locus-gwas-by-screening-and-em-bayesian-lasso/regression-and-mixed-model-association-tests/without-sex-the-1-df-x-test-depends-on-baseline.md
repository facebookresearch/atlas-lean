# Without sex, the 1 df X test depends on baseline

This page asks whether the choice of baseline allele changes the 1 df additive association test for an X-chromosomal SNP. The setting assumes no X-inactivation, and the model leaves out the sex covariate.

For a bi-allelic X-chromosomal SNP with alleles $r, R$, individuals fall into five genotype groups: females $rr, rR, RR$ and males $r, R$. Let $S$ be sex, coded $S = 0$ for females and $S = 1$ for males. The additive covariate $G_A$ counts copies of the non-baseline allele named in its subscript. Under no X-inactivation (XCI), marked $N$, the two codings over the groups $(rr, rR, RR, r, R)$ are

$$G_{A,R,N} = (0,1,2,0,1)^\top,\quad G_{A,r,N} = (2,1,0,1,0)^\top.$$

A coding groups the genotypes that it gives the same value. $G_{A,R,N}$ groups the female $rR$ with the male $R$, and $G_{A,r,N}$ groups the female $rR$ with the male $r$. For a binary or continuous trait $Y$, with link $g$ of a generalized linear model, fit

$$g(E[Y]) = \beta_0 + \beta_A G_A$$

and test $\beta_A = 0$ with a Wald, score or likelihood-ratio test.

**Proposition.** For $G_{A,R,N}$ and $G_{A,r,N}$ in the model $g(E[Y]) = \beta_0 + \beta_A G_A$, that is without $S$, the two codings group the genotypes differently and give different tests.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. Chen, R. V. Craiu, L. J. Strug and L. Sun, "The X factor: A robust and powerful approach to X-chromosome-inclusive whole-genome association studies", Genetic Epidemiology 45 (2021), 694, <https://doi.org/10.1002/gepi.22422> (PMC9292551). Sections 2.1 and 2.2.
