# Tail move replaced by at most 15 head moves

This page compares two kinds of rearrangement moves on binary phylogenetic networks with a fixed number of reticulations. It asks how many head moves are needed to do the work of one tail move.

**Setting.** Work in tier-$k$ ($k>0$) of binary phylogenetic networks on a fixed leaf set. Here $k$ is a positive integer, and tier-$k$ is the set of binary phylogenetic networks with exactly $k$ reticulations (nodes with two incoming edges and one outgoing edge). For an edge $(u,v)$, $u$ is its tail and $v$ is its head. A *head move* relocates the head of an edge $(u,v)$ (the endpoint $v$) to a subdivision point of another edge. A *tail move* relocates the tail $u$ of an edge $(u,v)$ to a subdivision point of another edge. Both are allowed (*valid*) only when the result is again a binary phylogenetic network, and both preserve the tier. A move from $N$ to $N'$ is *replaced* by a sequence of moves when that sequence turns $N$ into $N'$.

**Theorem.** Any single valid tail move can be replaced by a sequence of at most $15$ head moves.

## Expansion

The replacement of a tail move is a case analysis on the relative position of the source edge $(x_L,a_L)$ and target edge $(x_R,a_R)$: a horizontal move between the two children of a split node costs at most $6$ head moves, a move between the two parents of a reticulation at most $4$, and the general cases (target not above or above the source, with or without a movable reticulation edge outside the target's subtree) at most $7$ or $15$.

## Sources

- Remie Janssen, "Heading in the right direction? Using head moves to traverse phylogenetic network space", arXiv:1810.09795: Theorem 3 (proved from Lemmas 18–23). <https://doi.org/10.48550/arXiv.1810.09795> Published version: Journal of Graph Algorithms and Applications 25 (2021) 263–310, <https://doi.org/10.7155/jgaa.00559>.
