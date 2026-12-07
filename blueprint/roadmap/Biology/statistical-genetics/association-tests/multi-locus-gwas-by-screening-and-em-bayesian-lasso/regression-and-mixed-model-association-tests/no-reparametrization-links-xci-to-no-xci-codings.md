# No reparametrization links XCI to no-XCI codings

This page asks whether the sex-adjusted 1 df additive model for an X-chromosomal SNP can be reparametrized from an X-inactivation coding to a no-X-inactivation coding. Such a reparametrization would make the two association tests equal.

For a bi-allelic X-chromosomal SNP with alleles $r, R$, individuals fall into five genotype groups: females $rr, rR, RR$ and males $r, R$. Code sex $S = 0$ for females and $S = 1$ for males. The additive covariate $G_A$ counts copies of the non-baseline allele named in its subscript, under the assumed X-inactivation (XCI) status. Here $I$ assumes XCI and $N$ assumes no XCI. Over the groups $(rr, rR, RR, r, R)$:

$$G_{A,R,I} = (0, \tfrac12, 1, 0, 1)^\top,\quad G_{A,r,N} = (2,1,0,1,0)^\top.$$

Let $\mathbf 1$ be the all-ones vector over individuals. For a binary or continuous trait $Y$, with link $g$ of a generalized linear model, the model is

$$g(E[Y]) = \beta_0 + \beta_S S + \beta_A G_A.$$

Its design matrices for the two codings are $X_1 = (\mathbf 1, S, G_{A,R,I})$ and $X_2 = (\mathbf 1, S, G_{A,r,N})$. The secondary columns $(\mathbf 1, S)$ are not tested, and the primary column $G_A$ is tested. A reparametrization linking the two codings is an invertible matrix $T$ with $X_2 = X_1 T$. It is block upper-triangular, with an invertible $2\times2$ block $T_{11}$ for the secondary columns, an invertible $1\times1$ block $T_{22}$ for the primary column, an upper-right block $T_{12}$ and a zero lower-left block.

**Proposition.** Consider reparametrizations as defined above. No such reparametrization links $G_{A,R,I}$ and $G_{A,r,N}$ in this model.

## Depends on

- [Invariance of GLM association tests under block-triangular reparametrization of the design](invariance-of-glm-tests-under-block-triangular-reparametrization.md)

## Proof depends on

None.

## Expansion

When $G_{A,R,I}$ and $G_{A,r,N}$ are compared without $G_S$, $X_2 = X_1T$ has no solution, because the rank of $(X_1, X_2)$ exceeds that of $X_1$.

## Sources

- B. Chen, R. V. Craiu, L. J. Strug and L. Sun, "The X factor: A robust and powerful approach to X-chromosome-inclusive whole-genome association studies", Genetic Epidemiology 45 (2021), 694, <https://doi.org/10.1002/gepi.22422> (PMC9292551). Section 2.2.
