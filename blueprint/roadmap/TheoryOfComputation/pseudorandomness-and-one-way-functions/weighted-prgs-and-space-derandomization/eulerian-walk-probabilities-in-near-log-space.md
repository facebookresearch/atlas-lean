# Eulerian walk probabilities in near-log space

How much space does a deterministic algorithm need to estimate, to inverse-polynomial accuracy, the probability that a random walk of a given length on an undirected graph or an Eulerian directed graph goes from one vertex to another?

An Eulerian directed graph is a directed graph in which the in-degree of every vertex equals its out-degree. An undirected graph is treated as the Eulerian digraph obtained by replacing each edge $\{u,v\}$ with the two directed edges $(u,v)$ and $(v,u)$. A $t$-step random walk from $u$ starts at $u$ and, at each of $t$ steps, follows an edge chosen uniformly at random among the edges leaving the current vertex. $N$ is the length of the input, $\mathrm{poly}(N)$ denotes a quantity bounded by a polynomial in $N$, and $\widetilde{O}(\log N)$ denotes $O(\log N\cdot(\log\log N)^{O(1)})$.

**Theorem.** There is a deterministic algorithm using space $\widetilde{O}(\log N)$, where $N$ is the input length, that given an undirected graph or, more generally, an Eulerian directed graph $G$, vertices $u,v$ and a length $t\le\mathrm{poly}(N)$, outputs the probability that a $t$-step random walk from $u$ ends at $v$ within additive error $\varepsilon=1/\mathrm{poly}(N)$.

Previously the best bounds for this problem, even for undirected graphs, were randomized space $O(\log N)$ (Aleliunas et al.) and deterministic space $O(\log^{3/2}N)$ (Saks–Zhou), both valid for arbitrary digraphs.

## Proof sketch

Powering the random-walk matrix is reduced to inverting Eulerian Laplacians of cycle-lifted graphs, whose adjacency matrix is the tensor product of the original one with a directed cycle. The inverse is computed in $\widetilde{O}(\log N)$ space by the deterministic Eulerian Laplacian solver.

## Depends on

- [Probability of an event for a random walk on a regular graph](../../../GraphTheory/graph-families-and-operations/expander-graphs/walk-prob.md)

## Proof depends on

- [Spectral approximation of graphs](../../../GraphTheory/algebraic-graph-theory/part-02/spectral-sparsification/spectral-approximation-of-graphs.md)
- [Eulerian Laplacian inversion in near-log space](eulerian-laplacian-inversion-in-near-log-space.md)

## Sources

- AmirMahdi Ahmadinejad, Jonathan Kelner, Jack Murtagh, John Peebles, Aaron Sidford and Salil Vadhan, "High-precision Estimation of Random Walks in Small Space", FOCS (2020), arXiv:1912.04524 — Theorem 1.1 (thm:main-intro); formal version Theorem thm:state_probs, Section "Estimating Random Walk Probabilities".
