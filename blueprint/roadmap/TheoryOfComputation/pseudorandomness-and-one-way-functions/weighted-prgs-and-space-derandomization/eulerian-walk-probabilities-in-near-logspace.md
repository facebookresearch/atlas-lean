# Eulerian walk probabilities in near-logspace

This page concerns estimating, deterministically and in very small space, the probability that a random walk of a given length on an undirected graph, or more generally on an Eulerian directed graph, started at one vertex ends at another vertex, to within inverse-polynomial additive error.

A directed graph is *Eulerian* if the indegree of every vertex equals its outdegree. A random walk on an undirected graph is the random walk on the Eulerian digraph obtained by replacing each undirected edge $\{u,v\}$ with the two directed edges $(u,v)$ and $(v,u)$. A *$t$-step random walk from $u$* starts at $u$ and, at each of $t$ steps, moves along an outgoing edge of the current vertex chosen uniformly at random (counting multiplicities). $N$ is the input length, that is, the bit length of the description of $G$, $u$, $v$ and $t$. $\widetilde{O}(\log N)$ denotes $O(\log N\cdot(\log\log N)^{O(1)})$. $\mathrm{poly}(N)$ denotes a quantity bounded by a polynomial in $N$, and $\varepsilon=1/\mathrm{poly}(N)$ means that the additive error $\varepsilon$ may be any desired inverse-polynomial accuracy.

**Theorem.** There is a deterministic algorithm using space $\widetilde{O}(\log N)$, where $N$ is the input length, that given an undirected graph or, more generally, an Eulerian directed graph $G$, vertices $u,v$ and a length $t\le\mathrm{poly}(N)$, outputs the probability that a $t$-step random walk from $u$ ends at $v$ within additive error $\varepsilon=1/\mathrm{poly}(N)$.

Previously the best bounds for this problem, even for undirected graphs, were randomized space $O(\log N)$ (Aleliunas et al.) and deterministic space $O(\log^{3/2}N)$ (Saks–Zhou), both valid for arbitrary digraphs.

## Proof sketch

Powering the random-walk matrix is reduced to inverting Eulerian Laplacians of cycle-lifted graphs, whose adjacency matrix is the tensor product of the original one with a directed cycle. The probability that a $t$-step walk from $u$ ends at $v$ is an escape probability in the cycle-lifted graph, and it is read off from the pseudoinverse of that graph's Laplacian. This pseudoinverse is computed in $\widetilde{O}(\log N)$ space by the Eulerian Laplacian solver.

## Depends on

- [Probability of an event for a random walk on a regular graph](../../../GraphTheory/graph-families-and-operations/expander-graphs/walk-prob.md)

## Proof depends on

- [Spectral approximation of graphs](../../../GraphTheory/algebraic-graph-theory/part-02/spectral-sparsification/spectral-approximation-of-graphs.md)
- [Eulerian Laplacian inversion in near-logspace](eulerian-laplacian-inversion-in-near-logspace.md)

## Sources

- AmirMahdi Ahmadinejad, Jonathan Kelner, Jack Murtagh, John Peebles, Aaron Sidford and Salil Vadhan, "High-precision Estimation of Random Walks in Small Space", FOCS (2020), arXiv:1912.04524, Theorem thm:main-intro (informal) and Theorem thm:state_probs.
