# Connected open enclosure of a compact set and a point

**Lemma (from the construction in Lebl’s proof of Corollary 7.2.8).** Let $U\subseteq\mathbb C$ be a nonempty connected open set, let $K\subset U$ be compact, and let $p\in U$. There is a connected open set $V$ containing $K\cup\{p\}$ whose closure in $\mathbb C$ is compact and contained in $U$.

Cover $K\cup\{p\}$ by finitely many closed discs contained in $U$. Since $U$ is path connected, join the center of the first disc to the center of each other disc by a path in $U$. The union $L$ of the discs and path images is compact and connected.

Use Lebl’s finite cover of $L$ by open discs of a common radius $r>0$ centered in $L$, with the concentric discs of radius $2r$ still contained in $U$. Take $V$ to be the union of the radius-$r$ discs. It is connected because it contains $L$ and each disc meets $L$. Its closure is the finite union of the corresponding closed radius-$r$ discs, so it is compact and lies in $U$.

## Depends on

- [Compact space](../../../../Topology/topological-spaces/compact-space.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md)

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §7.2.3, proof of Corollary 7.2.8, pp. 180–181, for the discs and paths; §7.2.4, proof of Theorem 7.2.9, p. 182, for adjoining the comparison point.
