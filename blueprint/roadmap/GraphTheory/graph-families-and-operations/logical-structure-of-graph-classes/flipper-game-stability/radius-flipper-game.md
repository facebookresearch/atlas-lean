# The Flipper game at fixed radius

Fix $r\in\mathbb N$. The initial arena is a nonempty simple undirected graph $G_0=G$. In round $i$, starting at $i=1$, play proceeds as follows:

1. If $G_{i-1}$ has exactly one vertex, Flipper wins.
2. Otherwise Connector (called *Localizer* in the paper) chooses a vertex $v$ of $G_{i-1}$. Keep the induced subgraph $H$ on all vertices reachable from $v$ by a path of length at most $r$ in $G_{i-1}$, including $v$ itself.
3. Flipper chooses one atomic flip $F=(A,B)$ with $A,B\subseteq V(H)$. The next arena is $G_i=H\oplus F$.

A strategy wins within $k$ rounds if it forces a win by round $k$ for every sequence of legal Localizer moves. Distances for a move are measured in the current arena, not in the initial graph or after that round's flip. This is the shrinking game of §2; the introduction describes the moves in the opposite order.

## Depends on

- [Atomic flips](atomic-flips.md)

## Sources

- Gajarský et al., “Flipper Games for Monadically Stable Graph Classes,” ICALP 2023, doi:10.4230/LIPIcs.ICALP.2023.128, §2, “Flipper game” and “Localization modes,” p. 128:8; compare the introductory description and Theorem 4 on p. 128:4.
