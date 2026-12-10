# Head move replaced by at most 16 tail moves

This page compares two kinds of rearrangement moves on binary phylogenetic networks with a fixed number of reticulations. It asks how many tail moves are needed to join two networks that differ by one head move, and which small networks are an exception.

**Setting.** Work in tier-$k$ ($k>0$) of binary phylogenetic networks on a fixed leaf set. Here $k$ is a positive integer, and tier-$k$ is the set of binary phylogenetic networks with exactly $k$ reticulations (nodes with two incoming edges and one outgoing edge). So a tier-1 network has exactly one reticulation. For an edge $(u,v)$, $u$ is its tail and $v$ is its head. A *head move* relocates the head of an edge $(u,v)$ (the endpoint $v$) to a subdivision point of another edge. A *tail move* relocates the tail $u$ of an edge $(u,v)$ to a subdivision point of another edge. Both are allowed only when the result is again a binary phylogenetic network, and both preserve the tier. $N$ and $N'$ denote two networks in the same tier on the same leaf set.

**Theorem.** If a head move turns $N$ into $N'$, and $N,N'$ are not two non-isomorphic tier-1 networks on two leaves, then $N$ and $N'$ are joined by a sequence of at most $16$ tail moves.

## Expansion

The replacement of a head move is a case analysis: a distance-1 head move costs at most $4$ tail moves; a head move whose new position lies below its old one costs at most $8$; the remaining case is reduced to two such moves, giving $16$. The two-leaf tier-1 exception exists because there the only two networks are not joined by any tail move.

## Sources

- Remie Janssen, "Heading in the right direction? Using head moves to traverse phylogenetic network space", arXiv:1810.09795: Theorem 4 (from Propositions 1–2). <https://doi.org/10.48550/arXiv.1810.09795> Published version: Journal of Graph Algorithms and Applications 25 (2021) 263–310, <https://doi.org/10.7155/jgaa.00559>.
