# Gavryushkin-Drummond geometry of ultrametric (tau-) tree space

Ultrametric phylogenetic trees parametrized by their inter-coalescent times form a space, tau-space, that is a CAT(0) orthant complex with unique, computable geodesics, giving a geometry for time-trees different from the restriction of the Billera–Holmes–Vogtmann metric.

Let $n\ge3$ and represent a rooted ultrametric tree with $n$ contemporaneous leaves (at time $0$) by its ranked topology $\mathcal R$ and the vector $\tau=(\tau_1,\dots,\tau_{n-1})\in\mathbb R_{\ge0}^{n-1}$, where $\tau_1$ is the time from the leaves to the first coalescence and $\tau_i$ ($i\ge2$) the time between the $(i-1)$-th and $i$-th coalescences. Glue the orthants of the ranked topologies along the faces $\tau_i=0$ ($i\ge2$), identifying two ranked topologies whose $(i-1)$-th and $i$-th events become simultaneous with the same tied tree, and equip the complex with the induced intrinsic length metric.

**Theorem (Gavryushkin–Drummond, 2016).** Under the hypotheses above, tau-space is a CAT(0) metric space; hence any two ultrametric trees are joined by a unique geodesic, which can be computed algorithmically, and the induced distances differ in general from those of the ultrametric subspace of BHV tree space:

$$
d_\tau\big(T,T'\big)=\inf\Big\{\mathrm{length}(\gamma):\ \gamma\ \text{a path in the orthant complex from }(\mathcal R,\tau)\text{ to }(\mathcal R',\tau')\Big\}.
$$

Adjacency of orthants mirrors moves in the ranked nearest-neighbour-interchange graph; the CAT(0) property is proved through a link condition for the orthant complex, and tau-space geodesics differ from both RNNI paths and BHV geodesics.

## Depends on

- [RNNI graph of ranked phylogenetic trees](../../ranked-nearest-neighbour-interchange/rnni-graph-of-ranked-phylogenetic-trees.md)

## Proof depends on

- [Metric cube complexes and Gromov's link condition](../../../../Geometry/geometric-group-theory/cat-0-groups/cube-complexes/metric-cube-complex-and-gromov-link-condition.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Ranked ultrametric trees and tau-coordinates.
2. Gluing orthants along ranked-tree adjacencies and the CAT(0) property.
3. Geodesic computation and comparison with BHV ultrametric space.

## Sources

- [A. Gavryushkin and A. J. Drummond, *The space of ultrametric phylogenetic trees*, Journal of Theoretical Biology (2016)](https://doi.org/10.1016/j.jtbi.2016.05.001)
