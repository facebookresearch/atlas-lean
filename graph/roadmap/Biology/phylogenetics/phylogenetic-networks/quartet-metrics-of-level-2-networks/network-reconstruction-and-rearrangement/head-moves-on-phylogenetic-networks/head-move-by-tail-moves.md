# Replacing a head move by at most 16 tail moves

Let $N$ and $N'$ be binary phylogenetic networks on the same set of at least two leaf labels, each with exactly $k>0$ reticulations. A head move relocates the head of an arc to a subdivision of another arc; a tail move relocates the tail instead. Each move must leave a binary network in the same tier.

Janssen states that if one head move takes $N$ to $N'$, then at most $16$ tail moves suffice to join them, except when $k=1$, there are exactly two leaves and $N$ and $N'$ are non-isomorphic.

## Depends on

- [Relocating one end of a network arc](relocating-one-end-of-a-network-arc.md)

## Proof depends on

- [Reversing a network endpoint move](reversing-a-network-endpoint-move.md), for reversing a simulation of the opposite move.
- The positive simulation bounds for the different relative positions of the two arcs are separate inputs, not consequences of reversibility.

## Expansion

The prerequisites in Janssen's Lemmas 24–28 and Propositions 1–2 include the bounds of $4$ tail moves for a distance-$1$ head move and $8$ for a head move to a position below its old one, the bound for the other positions, and the separation under tail moves of the two tier-$1$ networks on two leaves.

Check the exact hypotheses of the positive bounds against the source, in particular which positions can be handled by reversing a move. The two-leaf case explains the exclusion, not the bound in other tiers.

## Related results

- [The two-leaf obstruction to tail moves](the-two-leaf-obstruction-to-tail-moves.md)

## Sources

- Remie Janssen, *Heading in the right direction? Using head moves to traverse phylogenetic network space*, arXiv:1810.09795, Definitions 5–6, Lemmas 24–28, Propositions 1–2 and Theorem 4 (not read; unverified). <https://doi.org/10.48550/arXiv.1810.09795> Published version: Journal of Graph Algorithms and Applications 25 (2021) 263–310, <https://doi.org/10.7155/jgaa.00559>.
