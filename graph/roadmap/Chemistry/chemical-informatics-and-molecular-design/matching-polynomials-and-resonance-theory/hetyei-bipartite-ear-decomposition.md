# Hetyei Bipartite Ear Decomposition Theorem

A connected bipartite graph with an edge is elementary, meaning every edge lies in a perfect matching, exactly when it can be built from a single edge by successively adding paths of odd length.

Let $G$ be a finite connected bipartite graph with at least one edge. $G$ is elementary if it has a perfect matching and every edge of $G$ lies in some perfect matching. A bipartite ear decomposition of $G$ is a sequence of subgraphs $G_0\subseteq G_1\subseteq\cdots\subseteq G_r=G$ such that $G_0$ consists of a single edge with its two endpoints, and for $1\le t\le r$ the graph $G_t$ is obtained from $G_{t-1}$ by adding an ear $P_t$: a path of odd length (possibly a single edge) whose two endpoints are distinct vertices of $G_{t-1}$ and whose internal vertices, if any, do not belong to $G_{t-1}$.

Theorem. $G$ is elementary if and only if $G$ has a bipartite ear decomposition.

Since $G$ is bipartite, the two endpoints of every odd ear lie in opposite colour classes, and every $G_t$ is itself elementary.

## Context

Ear decompositions give a constructive description of molecular graphs in which every bond takes part in some Kekule structure, the graphs without fixed bonds. They are the main inductive tool behind fixed-bond detection, resonant-ring theorems and forcing results for benzenoids.

## Depends on

None.

## Proof depends on

None.

## Expansion

For the reverse direction argue by induction on $t$: an odd ear with internal vertices $x_1,\dots,x_{2s}$ between endpoints $a,b$ extends any perfect matching of $G_{t-1}$ by $x_1x_2,\dots,x_{2s-1}x_{2s}$, and combining a perfect matching of $G_{t-1}-a-b$ (which exists because $G_{t-1}$ is elementary and $a,b$ lie in opposite colour classes) with $ax_1,x_2x_3,\dots,x_{2s}b$ covers the remaining ear edges. For the forward direction fix a perfect matching $M$, start from an edge of $M$, and grow a maximal subgraph $G'$ with a bipartite ear decomposition in which $M$ restricts to a perfect matching; if $G'\ne G$, connectivity and the fact that every edge is allowed yield an $M$-alternating path leaving $G'$ and returning, which is an odd ear and contradicts maximality. Prerequisites: ears and ear decompositions as inductive data, the two-vertex deletion lemma for elementary bipartite graphs via Hall's theorem, alternating-path lemmas for perfect matchings, and the induction on the number of ears.

## Sources

- L. Lovasz, M. D. Plummer, Matching Theory, North-Holland (1986); AMS Chelsea reprint (2009), Thm. 4.1.6. [doi:10.1090/chel/367](https://doi.org/10.1090/chel/367)
