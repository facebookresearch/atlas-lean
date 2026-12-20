# Operation count of Sankoff's recursion

Let $S$ be a finite set of $k$ states, $\sigma$ observed states and $t$ a [tree](../felsenstein-s-pruning-algorithm/tree.md) whose edges carry costs in the [cost semiring](cost.md) $\mathbb{N} \cup \{\infty\}$. Sankoff's recursion computes, bottom-up, the table $(\mathrm{Sk}(u, a))_{a \in S}$ of [Sankoff's cost](sankoff.md) at every subtree $u$: at a leaf by the [leaf case](sankoff-leaf.md), and at an internal node from its children's tables by the [recursion at an internal vertex](sankoff-node.md), each minimum taken directly over all $k$ states. Cost model: each addition and each comparison of two costs is one operation, writing one entry of a leaf table is one operation, and nothing else costs anything.

The operation count $W_S(t)$ is:

- $W_S(t) = k$ for a leaf;
- for an internal node with children $l$ and $r$, $W_S(t) = W_S(l) + W_S(r) + k(4k - 1)$: for each of the $k$ states $s$ at the node, each of the two minima $\min_a \bigl(P(s, a) + \mathrm{Sk}(l, a)\bigr)$ takes $k$ additions and $k - 1$ comparisons, and one more addition adds the two minima.

The count depends only on the shape of $t$ and on $k$, not on the costs or on $\sigma$.

## Depends on

- [Rooted binary tree with transition weights](../felsenstein-s-pruning-algorithm/tree.md)
- [Min-plus cost semiring](cost.md)
- [Sankoff's algorithm](sankoff.md)
- [Sankoff's recursion at a leaf](sankoff-leaf.md)
- [Sankoff's recursion at an internal vertex](sankoff-node.md)

## Proof depends on

None.

## Sources

- *Algorithms for Phylogenetic Reconstructions*, lecture notes, Bielefeld University, summer 2019 version (prefaces by M. Vingron, J. Stoye, H. Luz and R. Wittler), <https://gi.cebitec.uni-bielefeld.de/_media/teaching/2019summer/phylogeny/phylogeny_ss19.pdf>, §5.3, pp. 29–30 (the bottom-up phase; processing one node takes $O(k^2)$ steps, $k$ the number of states (written $\sigma$ there), a minimum over all states at the child for each state at the node). The exact cost model and the operation count are this page's convention.
