# Infection times of an SIR epidemic with given contact intervals

Let $V$ be a finite set of individuals. For $i \in V$ let $t^0_i \in [0, \infty]$ be the time of an infection of $i$ from outside, and for $i \ne j$ let $\tau_{ij} \in (0, \infty]$ be the time from the infection of $i$ to its infectious contact with $j$; the value $\infty$ means that there is none. An individual is infected at the first of these events that reaches it, so the infection times $T_j \in [0, \infty]$, with $T_j = \infty$ if $j$ is never infected, satisfy

$$
T_j = \min \Bigl( t^0_j, \ \min_{i \ne j} \, (T_i + \tau_{ij}) \Bigr) \qquad (j \in V).
$$

Let $G_\tau$ be the directed graph on $V$ with an edge $(i, j)$ of cost $\tau_{ij}$ for all $i \ne j$ with $\tau_{ij} < \infty$, and let $\mu(i, j)$ be the [shortest-path distance](../../../../ComputerScience/graph-algorithms/graph-algorithm-bounds/dijkstra-with-a-binary-heap/shortest-path-distance.md) in $G_\tau$.

1. The system has exactly one solution, and it is $T_j = \min_{i \in V} \, (t^0_i + \mu(i, j))$.
2. An individual $j$ is infected, that is, $T_j < \infty$, if and only if $j$ is reachable in $G_\tau$ from some $i$ with $t^0_i < \infty$.

A minimum over the empty set is $\infty$. No condition on ties between contact times is needed.

## Depends on

- [Shortest-path distance in a directed graph with edge costs](../../../../ComputerScience/graph-algorithms/graph-algorithm-bounds/dijkstra-with-a-binary-heap/shortest-path-distance.md)

## Proof depends on

- [Shortest paths exist when edge costs are nonnegative](../../../../ComputerScience/graph-algorithms/graph-algorithm-bounds/dijkstra-with-a-binary-heap/shortest-paths-exist-for-nonnegative-costs.md), so that $\mu(i,j)<\infty$ exactly when $j$ is reachable from $i$, and then a shortest path attains it
- [Subpaths of shortest paths are shortest paths](../../../../ComputerScience/graph-algorithms/graph-algorithm-bounds/dijkstra-with-a-binary-heap/subpaths-of-shortest-paths.md)

## Expansion

The proof uses the shortest-path pages listed above: the minimum over paths solves the system by the last edge of a shortest path, and a solution with a smaller value somewhere is excluded by its earliest such individual, since all contact intervals are positive. No further steps need pages.

## Sources

- E. Kenah and J. M. Robins, Second look at the spread of epidemics on networks, Phys. Rev. E 76 (2007), 036113, <https://doi.org/10.1103/PhysRevE.76.036113>, in the numbering of arXiv:q-bio/0610057v5, Section 2 (not read; unverified), for the epidemic model.

The form given here and its proof are derived here.
