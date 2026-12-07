# Sex-adjusted 1 df X test is baseline invariant

This page asks whether the 1 df additive association test for an X-chromosomal SNP depends on which allele is taken as the baseline. The setting assumes no X-inactivation, and the model includes sex as a covariate.

For a bi-allelic X-chromosomal SNP with alleles $r, R$, individuals fall into five genotype groups: females $rr, rR, RR$ and males $r, R$. Code sex $S = 0$ for females and $S = 1$ for males. The additive covariate $G_A$ counts copies of the non-baseline allele named in its subscript. Under no X-inactivation (XCI), marked $N$, over the groups $(rr, rR, RR, r, R)$:

$$G_{A,R,N} = (0,1,2,0,1)^\top,\quad G_{A,r,N} = (2,1,0,1,0)^\top.$$

Let $\mathbf 1$ be the all-ones vector over individuals. For a binary or continuous trait $Y$, with link $g$ of a generalized linear model, fit

$$g(E[Y]) = \beta_0 + \beta_S S + \beta_A G_A$$

and test $\beta_A = 0$ with a Wald, score or likelihood-ratio test.

**Proposition.** With $S$ in the model, the test of $\beta_A = 0$ in $g(E[Y]) = \beta_0 + \beta_S S + \beta_A G_A$ is the same for $G_{A,R,N}$ and $G_{A,r,N}$, since $G_{A,r,N} = 2\cdot\mathbf 1 - S - G_{A,R,N}$.

## Depends on

- [Invariance of GLM association tests under block-triangular reparametrization of the design](invariance-of-glm-tests-under-block-triangular-reparametrization.md)

## Proof depends on

None.

## Expansion

This is an application of the block-triangular invariance theorem. Take the design matrices $X_1 = (\mathbf 1, S, G_{A,R,N})$ and $X_2 = (\mathbf 1, S, G_{A,r,N})$, with secondary columns $(\mathbf 1, S)$ and primary column $G_A$. Then $X_2 = X_1 T$ for the block upper-triangular matrix $T$ with diagonal blocks $T_{11} = I_2$ and $T_{22} = -1$ and upper-right block $T_{12} = (2, -1)^\top$. Including $S$ also guards against confounding by sex, since sex is associated with X-chromosomal genotypes by construction.

## Sources

- B. Chen, R. V. Craiu, L. J. Strug and L. Sun, "The X factor: A robust and powerful approach to X-chromosome-inclusive whole-genome association studies", Genetic Epidemiology 45 (2021), 694, <https://doi.org/10.1002/gepi.22422> (PMC9292551). Section 2.2.
