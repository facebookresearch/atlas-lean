# Admixture graphs

## Graphs and lineage weights

- [Admixture graph](admixture-graph.md)
- [Edges of an admixture graph](edge.md)
- [Probability that a lineage passes through a node](visit.md)
- [Lineage weight of an edge in an admixture graph](weight.md)
- [Probability of a root-ward path in an admixture graph](path-prob.md)
- [Root-ward paths from a node of an admixture graph](paths.md)
- [First-step equation for visit probabilities](visit-eq.md)
- [A lineage visits its own node with probability one](visit-self.md)
- [Nonnegativity of visit probabilities](visit-nonneg.md)
- [Visit probabilities are at most one](visit-le-one.md)
- [Every lineage reaches the root](visit-root.md)
- [First-step equation for root-ward paths](paths-eq.md)
- [Admixture proportions are at most one](prop-le-one.md)
- [A lineage from an ancestor never passes through its descendant](visit-eq-zero-of-trans-gen.md)
- [A lineage from a parent never passes through its child](visit-eq-zero-of-mem-parents.md)
- [Nonnegativity of lineage weights](weight-nonneg.md)
- [Lineage weights are at most one](weight-le-one.md)
- [First-step recursion for lineage weights](weight-eq.md)
- [Lineage weight recursion at an admixture node](weight-admixture.md)
- [Lineage weight recursion at a tree node](weight-tree.md)
- [Path-sum formula for lineage weights](weight-eq-sum-paths.md)
- [Tree-shaped admixture graph](is-tree.md)
- [Visit probabilities on a tree are zero or one](visit-eq-zero-or-one.md)
- [Lineage weights on a tree are zero or one](weight-eq-zero-or-one.md)

## Repeated pulses

Trace a recipient lineage towards the root. A pulse lets it switch to the donor line;
there is no switch back. The edge out of the oldest donor records whether it ever
switched. By contrast, [every lineage reaches the root](visit-root.md), including
one that stayed on the recipient line throughout.

- [Admixture graph of repeated pulses](pulse-graph.md)
- [Donor-edge weight after repeated pulses](donor-weight.md)
- [Exact donor ancestry and its constant-rate limit](donor-weight-eq-and-tendsto.md)

Take donor nodes $B_i$, recipient nodes $A_i$ and the same donor proportion
$m\in[0,1]$ at each pulse.
The limit scales the pulse size and the number of opportunities together.
Comparing [drift models](drift-model.md) would also require specifying edge lengths
and tracking contributions along both lines; the comparison here is only of donor ancestry.

## The routing kernel

- [Routing kernel for several lineages at a node](route-prob.md)
- [Routing probabilities are nonnegative](route-prob-nonneg.md)
- [Sending a lineage to a non-parent has routing probability zero](route-prob-eq-zero.md)
- [Off the root, routing probabilities over parent assignments sum to one](sum-route-prob-parents.md)
- [Routing kernel rows at non-root nodes sum to one](sum-route-prob.md)
- [At the root every nonempty routing has probability zero](route-prob-root.md)
- [With at least one lineage, the routing kernel's root row has mass zero](sum-route-prob-root.md)
- [The empty routing has probability one at every node](route-prob-zero.md)

## The induced drift model

- [The two admixture proportions of a two-parent node sum to one](prop-eq-one-sub-of-parents-eq-pair.md)
- [Drift model of an admixture graph](drift-model.md)
- [A tree-shaped admixture graph has binary loadings](has-binary-loadings-of-is-tree.md)
- [Three-population test is nonnegative on a tree](f3-nonneg-of-is-tree.md)
- [Three-population statistic at an admixture node](f3-admixture.md)
- [Three-population statistic at an admixture node without edge drift](f3-admixture-of-len-eq-zero.md)
- [Root-relative second moment on a tree is the shared lineage length](root-second-moment-eq-sum-inter-of-is-tr.md)
- [Three-population statistic at an admixture node with proportion one](f3-admixture-of-prop-eq-one.md)
- [Three-population statistic at an admixture node with proportion zero](f3-admixture-of-prop-eq-zero.md)
- [Drift on the edge to a single parent adds its length to f3](f3-of-parents-eq-singleton.md)
- [Three-population statistic of an admixture followed by private drift](f3-admixture-of-parents-eq-singleton.md)

- [Single-root stochastic admixture graphs realize the drift model](admixture-graphs-as-graphical-models-soraggi-wiu.md)
- [A pulse followed by binomial resampling realizes the drift model](neutral-wright-fisher-on-an-admixture-graph-real.md)

## Phylogenetic networks and their routing kernel

- [Phylogenetic network (routing skeleton)](phylo-network.md)
- [Inheritance probability of a parent](inherit.md)
- [Parent-to-child digraph of a phylogenetic network](g.md)
- [The digraph of a phylogenetic network is acyclic](is-acyclic.md)
- [The in-neighbours in the network digraph are the parents](parents-of-to-digraph.md)
- [The root has no parent in the network digraph](parents-of-root.md)
- [Off the root a node has one or two parents in the network digraph](card-parents-of.md)
- [Inheritance probabilities are nonnegative](inherit-nonneg.md)
- [Off the parent set the inheritance probability is zero](inherit-eq-zero.md)
- [Off the root the inheritance probabilities sum to one](sum-inherit.md)
- [Reticulation node](is-reticulation.md)
- [Branch length as an age difference](branch-length.md)
- [Property that all branch lengths are nonnegative](nonneg-lengths.md)
- [Age monotonicity gives nonnegative branch lengths](nonneg-lengths-2.md)
- [Being a parent is adjacency in the network digraph](mem-parents.md)
- [Inheritance probabilities are at most one](inherit-le-one.md)
- [At a two-parent node the inheritance probabilities are γ and 1 − γ](inherit-eq-one-sub.md)
- [Routing kernel of a phylogenetic network](route-prob-2.md)
- [Routing probabilities of a phylogenetic network are nonnegative](route-prob-nonneg-2.md)
- [In a network, sending a lineage to a non-parent has probability zero](route-prob-eq-zero-2.md)
- [Off the root, network routing over parent assignments sums to one](sum-route-prob-parents-2.md)
- [Network routing kernel rows at non-root nodes sum to one](sum-route-prob-2.md)
- [At the network root every nonempty routing has probability zero](route-prob-root-2.md)
- [With at least one lineage, the network root row has mass zero](sum-route-prob-root-2.md)
- [Active graph of a phylogenetic network](active-graph.md)
- [With zero-one inheritance probabilities the active graph is a tree](is-rooted-tree-active-graph.md)
- [With zero-one inheritance probabilities routing is deterministic](route-prob-of-zero-one.md)
- [A reticulation with 0 < γ < 1 means the active graph is not a tree](not-is-rooted-tree-active-graph.md)

- [Genic selection breaks the uncorrelated-increment hypothesis of the drift model](non-neutral-dynamics-break-the-drift-model-hypot.md)
