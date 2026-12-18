# Jansson-Sung level-1 networks from dense triplet sets

Given a dense set of rooted triplets, containing at least one triplet for every three leaves, a level-1 phylogenetic network consistent with all of them, if any exists, can be constructed in polynomial time.

Let $X$ be a set of $n\ge3$ leaves and $R$ a set of rooted triplets $xy|z$ that is dense: for every 3-subset of $X$ at least one of its three triplets lies in $R$. A rooted network is level-1 if every biconnected component contains at most one reticulation; it is consistent with $xy|z$ if it displays some rooted tree whose restriction to $\{x,y,z\}$ is $xy|z$, and consistent with $R$ if it is consistent with every triplet in $R$.

**Theorem (Jansson–Sung, 2006).** Under the hypotheses above, there is an algorithm running in time polynomial in $n$ that either outputs a level-1 network consistent with every triplet of $R$ or correctly reports that none exists:

$$
R\ \text{dense}\ \implies\ \text{level-1 consistency of }R\ \text{decidable and constructible in time }n^{O(1)} .
$$

The algorithm recursively partitions $X$ into maximal SN-sets determined by $R$ and combines level-1 networks on the parts.

## Depends on

- [A rooted binary tree is determined by its triplets](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/eq-of-displays-triplet-iff.md)

## Proof depends on

- [A rooted binary tree is determined by its triplets](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/eq-of-displays-triplet-iff.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Rooted triplets displayed by level-1 networks and consistency with a triplet set.
2. SN-sets and recursive decomposition of dense triplet sets.
3. Polynomial-time construction or rejection.

## Sources

- [J. Jansson and W.-K. Sung, *Inferring a level-1 phylogenetic network from a dense set of rooted triplets*, Theoretical Computer Science (2006)](https://doi.org/10.1016/j.tcs.2006.06.022)
