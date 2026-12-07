# Sex-interaction X tests are coding invariant

This page asks whether association tests for an X-chromosomal SNP that include sex and a gene–sex interaction term depend on the choice of the baseline allele or on the assumed X-inactivation status.

For a bi-allelic X-chromosomal SNP with alleles $r, R$, individuals fall into five genotype groups: females $rr, rR, RR$ and males $r, R$. Code sex $S = 0$ for females and $S = 1$ for males. The additive covariate $G_A$ counts copies of the non-baseline allele named in its subscript. It depends on the baseline allele and on the assumed X-inactivation (XCI) status. Over the groups $(rr, rR, RR, r, R)$:

$$G_{A,R,I} = (0, \tfrac12, 1, 0, 1)^\top,\quad G_{A,r,I} = (1, \tfrac12, 0, 1, 0)^\top,\quad G_{A,R,N} = (0,1,2,0,1)^\top,\quad G_{A,r,N} = (2,1,0,1,0)^\top,$$

where $I$ assumes XCI and $N$ assumes no XCI. Let $G_D = (0,1,0,0,0)^\top$ indicate female heterozygotes. Let $G_S = G_A \times S$ be the elementwise product, which is $(0,0,0,0,1)^\top$ when $R$ is counted and $(0,0,0,1,0)^\top$ when $r$ is counted. For a binary or continuous trait $Y$, with link $g$ of a generalized linear model, the model with $S$ and $G_S$ is

$$g(E[Y]) = \beta_0 + \beta_S S + \beta_A G_A + \beta_{GS} G_S,$$

and the full model is

$$g(E[Y]) = \beta_0 + \beta_S S + \beta_A G_A + \beta_D G_D + \beta_{GS} G_S,$$

whose 3 df test is the test of $H_0 : \beta_A = \beta_D = \beta_{GS} = 0$. A test is any of the Wald, score or likelihood-ratio tests.

**Proposition.** With $S$ and $G_S$ in the model, the test of $\beta_A = \beta_{GS} = 0$ is the same for every choice of baseline allele and XCI assumption. The full 3 df test above is therefore invariant to the baseline allele and to the XCI assumption.

## Depends on

- [Invariance of GLM association tests under block-triangular reparametrization of the design](invariance-of-glm-tests-under-block-triangular-reparametrization.md)

## Proof depends on

None.

## Expansion

This is an application of the block-triangular invariance theorem. The secondary columns are again $(\mathbf 1, S)$, where $\mathbf 1$ is the all-ones vector. The primary block $(G_A, G_S)$ of one coding is an invertible linear image of the other's primary block plus secondary columns, so the theorem applies.

## Sources

- B. Chen, R. V. Craiu, L. J. Strug and L. Sun, "The X factor: A robust and powerful approach to X-chromosome-inclusive whole-genome association studies", Genetic Epidemiology 45 (2021), 694, <https://doi.org/10.1002/gepi.22422> (PMC9292551). Sections 2.3–2.4.
