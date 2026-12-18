# Irreducible and aperiodic sized graphs

Let $\Gamma$ be a [sized graph](transfer-matrix-of-a-sized-graph.md), a finite directed multigraph whose edges carry sizes $\sigma(e)\in\mathbb Z_{>0}$. Its *relay graph* $\hat\Gamma$ is the directed multigraph obtained by replacing each edge $e$ from $a$ to $b$ of size $m=\sigma(e)$ by a directed path from $a$ to $b$ with $m$ edges, passing through $m-1$ new vertices (the relay nodes) that belong to $e$ alone. Every edge of $\hat\Gamma$ has size $1$, and the vertices of $\Gamma$ are among those of $\hat\Gamma$.

A sized graph $\Gamma$ with at least one vertex, and its transfer matrix, are called *irreducible* if any two vertices of $\hat\Gamma$, equal or not, are joined by a directed path of positive length in $\hat\Gamma$ (so $\hat\Gamma$ is strongly connected and has at least one edge), and *aperiodic* if moreover $\hat\Gamma$ is aperiodic. A strongly connected directed graph is *periodic with parameter* $d\ge1$ if its vertex set can be partitioned into $d$ classes $V_0,\ldots,V_{d-1}$ so that every edge with source in $V_j$ has its target in $V_{j+1\bmod d}$; its *period* is the largest such $d$, and it is aperiodic when the period is $1$.

## Depends on

- [Transfer matrices of sized graphs](transfer-matrix-of-a-sized-graph.md)

## Proof depends on

None.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009: §V.5.2, Definitions V.5 and V.6, printed pp. 341–342; §V.6.2, the relay construction and the definition of irreducible and aperiodic sized graphs, printed pp. 357–358. [Author PDF](https://ac.cs.princeton.edu/home/AC.pdf).
