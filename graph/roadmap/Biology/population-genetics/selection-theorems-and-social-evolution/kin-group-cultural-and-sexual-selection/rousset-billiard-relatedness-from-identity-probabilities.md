# Rousset–Billiard relatedness from identity probabilities and coalescence times in subdivided populations

Rousset and Billiard measured relatedness in finite subdivided populations by a ratio of differences of identity probabilities; when mutations mark the two lineages independently, this ratio tends, as the mutation rate tends to zero, to a ratio of differences of expected coalescence times.

Let a neutral population be subdivided into $n_d \ge 2$ demes of $N \ge 2$ diploid individuals with constant sizes and dispersal such that pairs of lineages coalesce with probability one. For the two distinct gene copies within one individual, two genes in distinct individuals of the same deme, and two genes drawn at random, let $T_0, T_1, \bar T$ be their coalescence times, with $\mathbb{E}[T_0] < \mathbb{E}[\bar T]$ and finite second moments. Conditional on the genealogy, let mutations fall on each of the two branches as independent Poisson processes of rate $u > 0$, each creating a new allele, and let $Q_0, Q_1, \bar Q$ be the probabilities of identity in state.

**Theorem (Rousset and Billiard, 2000).** Under the hypotheses above, two genes are identical in state iff neither branch carries a mutation, so $Q_x = \mathbb{E}[e^{-2uT_x}]$, and as $u \to 0$

$$
R = \frac{Q_1 - \bar Q}{Q_0 - \bar Q} \longrightarrow \frac{\mathbb{E}[\bar T] - \mathbb{E}[T_1]}{\mathbb{E}[\bar T] - \mathbb{E}[T_0]},
$$

which is the relatedness Rousset and Billiard use to measure kin selection in finite populations with localized dispersal. The identity $Q_x = \mathbb{E}[e^{-2uT_x}]$ uses the independence of mutation on the two branches; correlated mutation would change it. The model-specific kin-competition terms entering the selection condition are not stated here.

## Depends on

None.

## Proof depends on

- [Pairwise mutation counts from an integrable coalescence time](../../../coalescent-theory/structured-coalescent/expected-pairwise-differences-equal-theta-times.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Genealogy, independent Poisson marking of the two branches and identity in state.
2. Identity $Q_x = \mathbb{E}[e^{-2uT_x}]$ and its first-order expansion in $u$.
3. Low-mutation limit of the relatedness ratio and its use in kin selection (selection terms not stated).

## Sources

- [F. Rousset and S. Billiard, *A theoretical basis for measures of kin selection in subdivided populations: finite populations and localized dispersal*, J. Evol. Biol. 13 (2000), 814–825](https://doi.org/10.1046/j.1420-9101.2000.00219.x)
