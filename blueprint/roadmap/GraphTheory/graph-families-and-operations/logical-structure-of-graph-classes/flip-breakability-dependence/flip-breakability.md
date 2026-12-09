# Flip-breakability at every radius

A class $\mathcal C$ of simple undirected graphs is *flip-breakable* if for each $r\in\mathbb N$ there are a number $k_r\in\mathbb N$ and a function $N_r:\mathbb N\to\mathbb N$ with the following property. For every $m\in\mathbb N$, every $G\in\mathcal C$ and every $W\subseteq V(G)$ with $|W|\ge N_r(m)$, there are $A,B\subseteq W$, each of size at least $m$, and a $k_r$-flip $H$ of $G$ such that no path of length at most $r$ in $H$ joins a vertex of $A$ to a vertex of $B$.

Thus $\operatorname{dist}_H(A,B)>r$: the two sets must be disjoint, but vertices on the **same** side need not be far apart. The partition is of all of $V(G)$, and paths are tested in all of $H$, not just in $H[W]$. Shrinking the two sets to exactly $m$ vertices each gives the equivalent exact-size formulation. The threshold may grow with $m$; the number of parts $k_r$ may depend on the class and the radius, but not on $m$, $G$ or $W$.

## Depends on

- [Flips on a bounded vertex partition](k-flips.md)

## Proof depends on

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, *Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes*, [STOC 2024](https://doi.org/10.1145/3618260.3649739); [full version](https://arxiv.org/abs/2403.15201v2), Definition 1.2 and Section 4, “Graphs” and “Flips.”
