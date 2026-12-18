# Taylor and Veber's coalescent limits in subdivided populations with recurrent mass extinctions

In a population of many demes hit by recurrent mass extinctions with recolonisation from few founders, sample genealogies converge to a coalescent with simultaneous multiple mergers when such events are frequent enough.

Let $D \to \infty$ be the number of demes of an island-type population with migration between demes, in which, besides local reproduction, mass extinction events occur that empty a random fraction of the demes, which are then recolonised by individuals descending from a small number of founders. Consider a sample of $n$ genes taken from $n$ distinct demes, and time measured in units of the collecting-phase time scale, of order $D$ generations scaled by deme size.

**Theorem (Taylor and Véber, 2009).** As $D \to \infty$, the ancestral partition of the sample converges in finite-dimensional distributions to an exchangeable coalescent. If mass extinctions occur on the collecting time scale with a non-degenerate law of the fraction of demes affected, the limit is a $\Xi$-coalescent whose merger rates are determined by this law and by the recolonisation mechanism; if they are rarer, the limit is Kingman's coalescent, with rates

$$
\lambda_{b,2} = 1, \qquad \lambda_{b,k} = 0 \quad (k \ge 3)
$$

for each merging pair. The intermediate scattering phase within demes is integrated out, so the limiting coalescent describes only lineages in distinct demes.

## Depends on

- [Merger rates of a coalescent with simultaneous multiple collisions](../../../coalescent-theory/coalescents/xi-coalescents-simultaneous-multiple-collisions.md)
- [Scattering and collecting phases of the many-demes coalescent](../../../coalescent-theory/structured-coalescent/many-demes-scattering-collecting-phases.md)

## Proof depends on

- [The Ξ-coalescent rate matrix on partitions of a finite sample](../../../coalescent-theory/coalescents/xi-coalescent-partition-valued-ctmc-and-restrict.md)
- [Möhle–Sagitov classification of the coalescent limits of Cannings models](../../../coalescent-theory/multiple-merger-coalescents/coalescent-limits-of-cannings-models/mohle-sagitov-classification-limiting-merger-rat.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Island model with local reproduction, migration, and mass extinction-recolonisation events; the ancestral process of lineages in distinct demes.
2. Separation of time scales between fast within-deme events and the slow collecting phase as $D \to \infty$.
3. Identification of the limiting $\Xi$-coalescent or Kingman coalescent according to the frequency and size of mass extinctions.

## Sources

- [Taylor and Véber, *Coalescent processes in subdivided populations subject to recurrent mass extinctions*, Electronic Journal of Probability (2009)](https://doi.org/10.1214/ejp.v14-595)
