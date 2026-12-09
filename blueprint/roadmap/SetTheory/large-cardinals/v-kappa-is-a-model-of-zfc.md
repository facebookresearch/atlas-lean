# $V_\kappa$ is a model of ZFC for an inaccessible cardinal $\kappa$

Let $\kappa$ be a [strongly inaccessible cardinal](../cardinal-arithmetic/strongly-inaccessible-cardinal.md), an uncountable regular strong limit cardinal, and let $V_\kappa = \bigcup_{\alpha < \kappa} V_\alpha$ be the $\kappa$-th level of the cumulative hierarchy, where $V_0 = \emptyset$, $V_{\alpha+1} = \mathcal{P}(V_\alpha)$ and $V_\gamma = \bigcup_{\alpha < \gamma} V_\alpha$ for limit $\gamma$. Then $(V_\kappa, \in)$ satisfies every axiom of ZFC.

The theorem is proved in ZFC, as a scheme: for each axiom $\varphi$ of ZFC, ZFC proves that $\varphi$ holds relativized to $V_\kappa$ for every inaccessible $\kappa$; with the formalized satisfaction relation for set structures it is the single statement $(V_\kappa, \in) \models \mathrm{ZFC}$. Monk first shows that $V_\gamma$ satisfies ZFC without replacement for every limit ordinal $\gamma > \omega$, and that $V_\kappa$ is the set $H(\kappa)$ of sets hereditarily of cardinality less than $\kappa$ when $\kappa$ is inaccessible; replacement then holds because the image of a set of cardinality less than $\kappa$ under a function into $V_\kappa$ has fewer than $\kappa$ elements and, by regularity, bounded ranks. By Gödel's second incompleteness theorem ZFC therefore does not prove that an uncountable inaccessible cardinal exists, if ZFC is consistent.

## Depends on

- [Strongly inaccessible cardinal](../cardinal-arithmetic/strongly-inaccessible-cardinal.md)

- [The cumulative hierarchy](../axiomatic-set-theory/rank-and-the-von-neumann-hierarchy/cumulative-hierarchy.md).
- [ZFC as a first-order theory](../axiomatic-set-theory/zermelo-fraenkel-axioms/zfc-axioms.md).
- [Relativizing a formula to the rank segment](../axiomatic-set-theory/transitive-models-and-absoluteness/relativization-of-a-formula-to-a-class-or-set.md).

## Proof depends on

- [Inaccessible cardinals are the regular beth fixed points](inaccessible-cardinals/inaccessible-cardinals-are-the-regular-b.md), for $\kappa = \beth_\kappa$, which gives $V_\kappa = H(\kappa)$

## Sources

- J. D. Monk, *Notes on Set Theory*, lecture notes, University of Colorado Boulder, edition of July 22, 2024, <http://euclid.colorado.edu/~monkd/full.pdf>: Chapter 14, Theorems 14.14, 14.15 and 14.16 with their proofs; Chapter 12, Lemma 12.54; and Chapter 26, the introduction to Mahlo cardinals (the unprovability of the existence of inaccessible cardinals).
