# Which numbers of leaves and hybrid vertices occur in an admixture graph

Let $X$ be a finite set of $n\ge 1$ labels and let $k\ge 0$ be an integer. As on the page on [rooted binary phylogenetic networks](../../../coalescent-theory/level-1-network-identifiability/rooted-binary-network.md), the root has indegree zero and outdegree two, the leaves are labelled bijectively by $X$, and parallel edges are allowed and count separately in the degrees.

There is a rooted binary phylogenetic network on $X$ with exactly $k$ hybrid vertices if and only if $n+k\ge 2$. So the only excluded pair is $(n,k)=(1,0)$.

## Depends on

- [Rooted Binary Network](../../../coalescent-theory/level-1-network-identifiability/rooted-binary-network.md)

## Proof depends on

- [Tree vertices in an admixture graph](tree-vertices-in-an-admixture-graph.md), for the excluded pair

## Expansion

A good expansion describes the two ways to enlarge a network at an edge that the proof uses: a new tree vertex with a new leaf, and a tree vertex joined to a hybrid vertex by two parallel edges. It also looks for a published form of the criterion.

## Background

- [Tree lower bound for admixture graphs](tree-lower-bound-for-admixture-graphs.md): a lower bound for the number of networks in every case that occurs.

## Sources

- M. Mansouri, *Counting general phylogenetic networks*, Australasian Journal of Combinatorics 83(1) (2022), 40–86, <https://ajc.maths.uq.edu.au/v83.p040>, §2.1, p. 43: background, for general phylogenetic networks with multiple edges.
- The criterion and its proof are derived here.
