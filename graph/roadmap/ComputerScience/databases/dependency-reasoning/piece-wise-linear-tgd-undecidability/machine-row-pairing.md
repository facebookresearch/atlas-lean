# Matching head and departure tiles in a machine row

Let a row satisfy the horizontal rules in [Tile rules for a Turing machine computation](machine-row-tiles.md). Write $q_0$ for the start state.

The interior of the row splits into plain tiles and disjoint adjacent pairs of the forms

$$
[a,q,r]\,[b,q,L] \qquad\text{or}\qquad [a,q,R]\,[b,q,l],
$$

with one possible exception: the first interior tile may be an unpaired head $[a,q_0,l]$. Here $a,b$ are tape symbols and both members of each pair carry the same state $q$. There is no unpaired departure tile.

## Depends on

- [Tile rules for a Turing machine computation](machine-row-tiles.md)

## Proof depends on

None.

## Sources

- D. Gottesman and S. Irani, [The Quantum and Classical Complexity of Translationally-Invariant Tiling and Hamiltonian Problems](https://theoryofcomputing.org/articles/v009a002/v009a002.pdf), *Theory of Computing* 9(2) (2013), §3, Table 3 on p. 45 and the horizontal pairing argument on p. 46 in the proof of Theorem 2.2.
