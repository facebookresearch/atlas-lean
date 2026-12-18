# Notohara's structured coalescent under weak migration

When migration between finitely many colonies is weak, the coalescence time of two genes from different colonies, scaled by the migration rate, converges to the meeting time of two independent copies of the colony migration chain.

Let $d \ge 2$ colonies have relative sizes $c_1,\dots,c_d \gt 0$, let the backward migration rates be $\varepsilon m_{ij}$ with $(m_{ij})$ irreducible, and let two lineages in colony $k$ coalesce at rate $1/c_k$. Let $T_{ij}$ be the coalescence time of two genes sampled in colonies $i$ and $j$, and let $X$, $Y$ be independent continuous-time Markov chains on the colonies with jump rates $m_{ij}$, started at $i$ and $j$.

**Theorem (Notohara, 2001).** For $i \ne j$, as $\varepsilon \to 0$, the moment generating function of $\varepsilon T_{ij}$ converges to that of $\tau_{ij}$, so that

$$
\varepsilon\,T_{ij} \xrightarrow{\ d\ } \tau_{ij} = \inf\{t \ge 0 : X_t = Y_t\},
$$

while for $i = j$ the time $T_{ii}$ stays bounded in law. The limit holds for times $t \gt 0$ only in the sense that two genes from one colony are already coalesced on the migration time scale, whereas at $t = 0$ they are distinct, so statements about samples with several genes per colony are made at positive times or after projecting each colony onto one lineage. The source obtains these limits by a perturbation expansion of the moment generating functions of the coalescence time, of the number of segregating sites and of the number of alleles, solving the resulting recurrences in some cases.

## Depends on

- [Structured coalescent for n lineages with a general migration matrix](../../../coalescent-theory/structured-coalescent/structured-coalescent-for-n-lineages-with-a-gene.md)
- [Distribution of the pairwise coalescence time in the island model](../../../coalescent-theory/structured-coalescent/island-coalescence-time-distribution.md)

## Proof depends on

- [Kolmogorov backward equation](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/has-deriv-at-ctmc-transition-backward.md)
- [Coalescing random walks dual to the voter model on a finite graph](../../../coalescent-theory/structured-coalescent/coalescing-random-walks-dual-to-the-voter-moran.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The structured coalescent with weak migration $\varepsilon m_{ij}$ and the linear system for the moment generating functions of coalescence times.
2. A perturbation expansion in $\varepsilon$ in which within-colony coalescence is fast and colony lineages perform the migration chain on the slow time scale.
3. Identification of the limit with the meeting time of independent migration chains, and the analogous recurrences for segregating sites and allele numbers.

## Sources

- [Notohara, *The structured coalescent process with weak migration*, Journal of Applied Probability (2001)](https://doi.org/10.1239/jap/996986639)
