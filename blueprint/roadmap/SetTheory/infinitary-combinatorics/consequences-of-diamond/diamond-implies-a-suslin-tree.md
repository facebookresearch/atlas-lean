# The diamond principle implies that there is a Suslin tree

If the [diamond principle](../diamond-principle/diamond-principle.md) holds at $\aleph_1$, then there is a [Suslin tree](../aronszajn-suslin-and-special-trees/suslin-trees/suslin-tree.md): a tree of height $\omega_1$ with no uncountable branches and no uncountable antichains.

Monk builds the tree on the underlying set $\omega_1$, with level $\alpha$ the set $\{\omega \cdot \alpha + m : m \in \omega\}$, by recursion on the height, so that every node has extensions on every higher level and every node splits at the next level. At a limit level $\alpha$, if the $\alpha$-th term $A_\alpha$ of the $\Diamond$-sequence is a maximal antichain of the tree built below $\alpha$, every node put on level $\alpha$ is chosen above some member of $A_\alpha$. For a maximal antichain $A$ of the final tree, the ordinals $\alpha$ such that the tree below $\alpha$ has underlying set $\alpha$ and $A \cap \alpha$ is a maximal antichain in it form a club in $\omega_1$, so some such $\alpha$ satisfies $A \cap \alpha = A_\alpha$; every node of height at least $\alpha$ then lies above a member of $A_\alpha$, so $A = A_\alpha$ is countable.

## Depends on

- [Diamond principle](../diamond-principle/diamond-principle.md)
- [Suslin tree](../aronszajn-suslin-and-special-trees/suslin-trees/suslin-tree.md)

## Proof depends on

- [Club set](../clubs-and-stationary-sets-in-well-orders/is-club.md), for the club of good levels of an antichain

## Sources

- J. D. Monk, *Notes on Set Theory*, lecture notes, University of Colorado Boulder, edition of July 22, 2024, <http://euclid.colorado.edu/~monkd/full.pdf>: Chapter 23, Lemma 23.14, Lemma 23.15 and Theorem 23.16 with their proofs; Chapter 22, Proposition 22.8 (for uncountable regular $\kappa$, an eventually branching $\kappa$-tree whose antichains all have size less than $\kappa$ is a $\kappa$-Suslin tree).
