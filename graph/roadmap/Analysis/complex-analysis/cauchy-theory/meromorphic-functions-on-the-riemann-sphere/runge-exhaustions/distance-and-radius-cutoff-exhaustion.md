# Distance and radius cutoffs give a compact exhaustion

**Lemma (Lebl, Lemma 6.1.7).** Let $U$ be a nonempty proper open subset of $\mathbb C$, and let $d(z,\partial U)$ be the Euclidean distance from $z$ to the boundary of $U$. For each integer $n\ge 1$, set

$$
A_n=\{z\in U:|z|\le n,\ d(z,\partial U)\ge 1/n\}.
$$

Each $A_n$ is compact, $A_n\subseteq\operatorname{int}(A_{n+1})$ for the planar interior, and $\bigcup_{n\ge 1}A_n=U$. Every compact subset of $U$ is contained in some $A_n$.

## Depends on

- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Interior of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md)
- [The distance to a set is 1-Lipschitz](../../../../../Topology/metric-spaces/distance-to-a-set.md)

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md)
- [Compactness by finite subcovers](../../../../../Topology/compactness/compact-subsets/finite-subcover.md)

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §6.1, proof of Lemma 6.1.7 and Exercise 6.1.8, p. 152.
