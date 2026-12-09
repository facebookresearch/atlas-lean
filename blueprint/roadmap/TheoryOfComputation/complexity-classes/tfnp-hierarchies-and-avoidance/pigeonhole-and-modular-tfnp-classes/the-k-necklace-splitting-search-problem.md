# The k-NECKLACE-SPLITTING search problem

This page defines $k$-NECKLACE-SPLITTING, an explicit search problem in which a string of coloured beads is to be cut and its pieces shared among $k$ collections so that every colour is divided equally. Its two-collection case is NECKLACE-SPLITTING.

**Definition.** An open necklace (a string) has $ka_i$ beads of colour $i$ for $1\le i\le n$, where $k$ (the number of collections) and each $a_i$ are positive integers and $n$ is the number of colours; cut it in $(k-1)n$ places and distribute the pieces into $k$ collections with exactly $a_i$ beads of colour $i$ each (Alon). NECKLACE-SPLITTING is the case $k=2$.

## Depends on

- [The class TFNP](../../total-search-problems/tfnp.md)

## Proof depends on

None.

## Sources

- Aris Filos-Ratsikas and Paul W. Goldberg, "The Complexity of Splitting Necklaces and Bisecting Ham Sandwiches", STOC (2019), arXiv:1805.12559. Definition of Necklace Splitting (def:ns).
