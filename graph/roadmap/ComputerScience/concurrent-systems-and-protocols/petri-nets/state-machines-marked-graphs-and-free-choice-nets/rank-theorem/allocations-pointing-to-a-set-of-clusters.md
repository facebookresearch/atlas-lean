# Allocations pointing to a set of clusters

Let $N$ be an [extended free-choice net](../extended-free-choice-nets.md) that is [strongly connected](../connected-and-strongly-connected-nets.md) and has at least one place and one transition. Let $\mathcal{C}$ be a nonempty set of [clusters](../clusters-of-a-net.md) of $N$, and let $\overline{\mathcal{C}}$ be the set of the other clusters. An [allocation](../allocations-of-clusters.md) *points to* $\mathcal{C}$ if from every place of $N$ some path, possibly of length zero, leads to a place in a cluster of $\mathcal{C}$ and uses allocated transitions only.

1. Some allocation of $\overline{\mathcal{C}}$ points to $\mathcal{C}$.
2. Let $\alpha$ be an allocation of $\overline{\mathcal{C}}$ that points to $\mathcal{C}$, let $M$ be a marking for which $(N, M)$ is bounded, and let $\sigma$ be an infinite firing sequence from $M$ in which every transition that belongs to a cluster of $\overline{\mathcal{C}}$ is allocated by $\alpha$. Then some transition in a cluster of $\mathcal{C}$ occurs infinitely often in $\sigma$.

## Depends on

- [Extended free-choice nets](../extended-free-choice-nets.md)
- [Connected and strongly connected nets](../connected-and-strongly-connected-nets.md)
- [Clusters of a net](../clusters-of-a-net.md)
- [Allocations of clusters](../allocations-of-clusters.md)
- [Boundedness and safeness of Petri nets](../../boundedness-and-safeness.md)

## Proof depends on

None.

## Sources

- J. Desel and J. Esparza, *Free Choice Petri Nets*, Cambridge Tracts in Theoretical Computer Science 40, Cambridge University Press, 1995, author's copy <https://www.model.in.tum.de/~esparza/fcbook-middle.pdf>, Definition 4.23 (sequences that agree with an allocation), printed p. 74, Definition 6.4, printed p. 117, and Lemma 6.5 (Pointing Allocation Lemma) with its proof, printed pp. 118–120.
