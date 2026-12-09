# Extending a plane partition by stars preserves its saving

Let $P$ be a set of $n$ plane points in general position and let $S\subseteq P$ have $b$ points. If the complete geometric graph on $S$ admits a partition into at most $b-p$ plane subgraphs for an integer $p\geq1$, the complete geometric graph on $P$ admits a partition into at most $n-p$ plane subgraphs. The parts on $S$ can be retained unchanged, and every added part is a plane star.

## Depends on

- [The proper-crossing conflict graph of a complete geometric graph](../proper-crossing-conflict-graph.md), for plane parts and their edge partition.

## Proof depends on

- Create one star centered at each point of $P\setminus S$. Assign an edge with exactly one endpoint outside $S$ to that endpoint's star, and assign an edge with both endpoints outside $S$ to the earlier endpoint's star in a fixed ordering. No edge on $S$ is reassigned. No two edges at one star center cross properly, and there are at most $(n-b)+(b-p)=n-p$ nonempty parts.

## Sources

- A. Dumitrescu and J. Pach, [*Partitioning Complete Geometric Graphs on Dense Point Sets into Plane Subgraphs*](https://doi.org/10.4230/LIPIcs.GD.2024.9), GD 2024, §2, p. 9:3, Lemma 6.
