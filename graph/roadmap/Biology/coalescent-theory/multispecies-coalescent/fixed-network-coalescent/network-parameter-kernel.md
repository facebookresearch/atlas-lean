# Measurability of the gene-tree law in the network parameters

Fix a finite, time-consistent rooted binary network shape with leaves labelled bijectively by a
nonempty set $X$. Fix the root population of infinite duration and one sample per taxon at a
single locus. Write $E$ for the edge set and $H$ for the set of reticulations. At each
reticulation distinguish one incoming edge. The parameter $\theta=(t,\gamma)$ specifies
nonnegative coalescent lengths $t_e$ for $e\in E$ and independent inheritance probabilities
$\gamma_h$ and $1-\gamma_h$ for the distinguished and other edges at $h\in H$. Use the product
Borel sets on $[0,\infty)^E\times[0,1]^H$, restricted to the parameter set when the lengths
are constrained by the node ages.

Let $N_\theta$ denote this network with these parameters and let $\mathcal G_X$ be the finite
discrete space of rooted binary gene-tree topologies on $X$. Beyond
[normalization](network-gene-tree-normalization.md), the goal is to show that for every
$A\subseteq\mathcal G_X$ the map

$$
\theta\longmapsto K(\theta,A)=\sum_{g\in A}p_{N_\theta}(g)
$$

is Borel measurable, including at zero branch lengths and inheritance probabilities $0$ and $1$.

## Depends on

- [Gene-tree topology weights under independent inheritance](network-gene-tree-weight.md)
- [A probability law at every input](../../../../Probability/kernels/markov-kernels/a-probability-law-at-every-input.md)

## Proof depends on

- [Normalization of the network gene-tree topology weights](network-gene-tree-normalization.md)
- [Routing kernel of a phylogenetic network](../../../population-structure/admixture-graph-models/admixture-graphs/route-prob-2.md)
- [Tavaré’s formula for the number of ancestral lineages](../../ancestral-lineage-counting-and-tavar-s-formula/tavare-prob.md)
- [Every ranked history is equally likely under random joining](../../ranked-labeled-histories-of-coalescent-trees/random-joining-singleton-eq-inv.md)

## Expansion

1. Specify one finite set of routing and merger histories for the fixed shape, including empty
   branches and histories of weight zero for some parameter values.
2. Establish Borel measurability of each history weight and of the mass of every topology event,
   both on the full product and on the parameter set restricted by node ages.

## Sources

Borel measurability of these event probabilities is the result to be derived here.

- [The fixed-network model](lineage-process.md) specifies the parameters and [the topology weights](network-gene-tree-weight.md) define $p_{N_\theta}(g)$.
- [The Markov kernel definition](../../../../Probability/kernels/markov-kernels/a-probability-law-at-every-input.md) specifies the eventwise measurability requirement.
