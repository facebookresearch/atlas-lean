# Cockerham's covariance between relatives with linkage

In a fixed pedigree with linked loci, the additive-by-additive variance enters the covariance of relatives with coefficient one quarter of the expected product of IBD counts at the two loci, which depends on the recombination fraction.

Let a genotypic value depend on two loci at recombination fraction $r\in[0,\tfrac12]$ through additive effects and additive-by-additive interaction only (no dominance), with ancestral additive variance $V_A$ and additive-by-additive variance $V_{AA}$; let relatives $X,Y$ belong to a fixed pedigree whose founders carry independent gametes drawn in Hardy–Weinberg and linkage equilibrium (distinct founder alleles independent), whose meioses are independent with recombination fraction $r$ between the loci, and in which $X,Y$ are non-inbred; let $N_1,N_2\in\{0,1,2\}$ be their IBD counts at the two loci and $\varphi_{XY}$ their kinship coefficient.

**Theorem (Cockerham, 1956).** Under the hypotheses above

$$
\operatorname{Cov}(G_X,G_Y)=2\varphi_{XY}V_A+\tfrac14\,\mathbb{E}[N_1N_2]\,V_{AA},
$$

and for unlinked loci the interaction term reduces to $(2\varphi_{XY})^2V_{AA}$. For half-sibs with unrelated, non-inbred parents and no other paths $\tfrac14\mathbb{E}[N_1N_2]=(1-2r+2r^2)/8$, and for full sibs with unrelated, non-inbred parents it equals $(1-2r+2r^2)/4+\tfrac18$; these reduce to $\tfrac1{16}$ and $\tfrac14$ at $r=\tfrac12$.

## Depends on

None.

## Proof depends on

- [Cockerham–Kempthorne variance components](../../covariance-between-relatives/cockerham-components.md)
- [Genetic covariance of relatives in Cockerham form](../../covariance-between-relatives/cov.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Pedigree model with independent founder gametes and recombining meioses.
2. Two-locus identity by descent for relatives with linkage and the coefficient E[N_1 N_2]/4.
3. Half-sib and full-sib coefficients and the unlinked limit.

## Sources

- [C. C. Cockerham, *Effects of linkage on the covariances between relatives*, Genetics 41 (1956), 138-141](https://doi.org/10.1093/genetics/41.1.138)
