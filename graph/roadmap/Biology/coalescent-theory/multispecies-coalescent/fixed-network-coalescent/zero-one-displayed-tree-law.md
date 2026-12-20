# Zero-one inheritance gives the displayed species-tree law

Let $N$ be a finite rooted binary, time-consistent network with leaves labelled bijectively by
$X=\{0,\ldots,n-1\}$, $n\geq 1$. Sample one lineage per taxon at one locus, with
[independent inheritance](lineage-process.md), finite edge lengths $t_e\geq 0$ in coalescent
units and an infinite root branch. Suppose that every reticulation has one incoming edge of
probability $1$ and the other of probability $0$.

Form the [selected displayed topology](zero-one-displayed-topology.md) by retaining the
probability-one edges, pruning unlabelled leaves and suppressing single-child vertices. Give each
remaining edge $a$ the length

$$
\ell_a=\sum_{e\in P_a} t_e,
$$

where $P_a$ is the path between its endpoints in the pruned tree before suppression. Keep an
edge even when $\ell_a=0$. Treat any path above the new root as part of the infinite root
branch, not as part of a daughter branch. In the [species tree](../species-tree.md) $T_N$,
each non-root internal vertex stores the length of the edge immediately above it. Omit pendant
lengths, set the unused root length to $0$ and allow either ordering of each pair of children.
A single surviving leaf represents the one-taxon tree.

The goal is to show that for **every** rooted binary gene-tree topology $g$ on $X$, identified
with its set of clusters, the [network weight](network-gene-tree-weight.md) equals the
[multispecies coalescent](../gene-tree-prob.md) probability of that same topology:

$$
p_N(g)=P_{T_N}(\{g\}).
$$

This includes networks without reticulations and networks in which some or all edge lengths vanish.

## Depends on

- [Gene-tree topology weights under independent inheritance](network-gene-tree-weight.md)
- [Displayed topology selected by zero-one inheritance](zero-one-displayed-topology.md)
- [Rooted binary species tree with branch lengths](../species-tree.md)
- [Species tree with nonnegative branch lengths](../nonneg-lengths.md)
- [The multispecies coalescent](../gene-tree-prob.md)

## Proof depends on

- [With zero-one inheritance the active graph is a rooted tree](../../../population-structure/admixture-graph-models/admixture-graphs/is-rooted-tree-active-graph.md)
- [With zero-one inheritance routing is deterministic](../../../population-structure/admixture-graph-models/admixture-graphs/route-prob-of-zero-one.md)
- [Coalescence along one branch](../branch-step.md)
- [Tavaré’s formula for block-count transitions](../../ancestral-lineage-counting-and-tavar-s-formula/exp-block-counting-generator-apply.md)
- [Chapman–Kolmogorov equation for the transition semigroup](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-add.md)
- [Transition function at time zero is the identity](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition-zero.md)
- [Random joining](../../ranked-labeled-histories-of-coalescent-trees/random-joining.md)
- [Tavaré’s probabilities sum to one](../sum-tavare-prob.md)
- [Law of the lineages leaving a species-tree branch](../exit-law.md)
- [The multispecies coalescent as a constructed process](../msc-realization-gene-tree-probability-equals-the.md)
- [Root branch length does not affect gene-tree probabilities](../gene-tree-prob-node-length.md)

## Expansion

1. Show that replacing each path $P_a$ by one branch of length $\ell_a$ preserves the joint
   law of the surviving lineages and all merger clusters, not just the number of survivors.
   Include branches of length zero.
2. Establish the equality for each topology after pruning and suppression, including the case
   of a path above the new root.

## Sources

The equality of topology probabilities is the result to be derived here.

- [Independent inheritance](lineage-process.md), [network weights](network-gene-tree-weight.md) and [the species-tree law](../gene-tree-prob.md) define the two sides of the equality.
- [Restriction of a species tree](../restrict-tree.md) and [addition of a branch length](../add-root-length.md) specify the length convention at a suppressed vertex.
