# Cyclic 5-Edge-Connectivity of Fullerene Graphs

Every fullerene graph is cyclically $5$-edge-connected: deleting at most four edges never splits it into two parts that both contain cycles, and five edges around a pentagon show the bound is sharp.

A fullerene graph is a finite $3$-connected $3$-regular plane graph all of whose faces are pentagons or hexagons. For a graph $G$, an edge set $S\subseteq E(G)$ is a cyclic edge cut if $G-S$ has at least two connected components that each contain a cycle. The graph $G$ is cyclically $k$-edge-connected if every cyclic edge cut has at least $k$ edges, and its cyclic edge-connectivity $c\lambda(G)$ is the minimum size of a cyclic edge cut.

Theorem. Every fullerene graph $F$ is cyclically $5$-edge-connected, and

$$
c\lambda(F)=5.
$$

The value $5$ is attained by the cut consisting of the five edges having exactly one endpoint on the boundary of a pentagonal face $P$: it separates the $5$-cycle $P$ from $F-V(P)$, which contains a cycle.

## Context

Cyclic edge-connectivity measures how robustly a carbon cage resists being split into two ring-containing fragments, and it is the main structural input for matching extendability, anti-Kekule and Clar-type results on fullerenes. The theorem shows fullerene cages are as cyclically connected as a cubic graph with pentagonal faces can be.

## Depends on

None.

## Proof depends on

None.

## Expansion

For the upper bound note that a pentagonal face is an induced cycle (fullerenes have girth $5$), so its five vertices send five distinct edges outward, and $F-V(P)$ has $n-5\ge 15$ vertices and at least as many edges, hence a cycle. For the lower bound take a minimum cyclic edge cut $S$ with $|S|\le 4$; minimality and planarity make $S$ correspond to a cycle of length $|S|$ in the dual triangulation, splitting the faces into two disk-like patches. A curvature (Euler) count on a patch bounded by $k$ cut edges, with all inner faces of size $5$ or $6$, shows that a patch containing a cycle must contain enough pentagons to force $k\ge 5$, contradicting $|S|\le 4$. Prerequisites: fullerene graphs as plane cubic maps, the girth-$5$ lemma, the correspondence between minimal edge cuts of a plane graph and cycles of its dual, Euler's formula for patches with boundary, and the case analysis of short dual cycles in a triangulation with vertex degrees $5$ and $6$.

## Sources

- T. Doslic, Cyclical edge-connectivity of fullerene graphs and (k,6)-cages, Journal of Mathematical Chemistry 33 (2003) 103-112. [doi:10.1023/A:1023299815308](https://doi.org/10.1023/A:1023299815308)
