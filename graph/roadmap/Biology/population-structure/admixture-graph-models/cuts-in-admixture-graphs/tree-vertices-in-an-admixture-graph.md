# Tree vertices in an admixture graph

Let $X$ be a finite set of $n\ge 1$ labels and let $k\ge 0$ be an integer. Consider a rooted binary phylogenetic network on $X$ with $k$ hybrid vertices. Parallel edges count separately in the degrees. Let $t$ count the tree vertices, meaning the vertices of indegree one and outdegree two, not the root. Then

$$t+2=n+k.$$

Thus $t=n+k-2$ whenever such a network exists. There is no such network for $n=1$ and $k=0$.

## Depends on

- [Rooted Binary Network](../../../coalescent-theory/level-1-network-identifiability/rooted-binary-network.md)

## Proof depends on

- [Vertex count and finiteness of general phylogenetic networks](general-phylogenetic-network-vertex-count.md)

## Expansion

- The partition of the vertices into the root, the leaves, the hybrid vertices and the tree vertices.
- The tree-vertex count and the obstruction when the sum of the numbers of leaves and hybrid vertices is less than two.

## Sources

- The tree-vertex identity and the excluded case are derived here from the binary degree conventions.
- M. Mansouri, *Counting general phylogenetic networks*, Australasian Journal of Combinatorics 83(1) (2022), pp. 40–86, §§2.1 and 4.0.2 (not read; unverified). Background on network enumeration only.
