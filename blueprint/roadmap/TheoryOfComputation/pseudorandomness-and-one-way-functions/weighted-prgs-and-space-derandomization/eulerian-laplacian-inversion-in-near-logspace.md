# Eulerian Laplacian inversion in near-logspace

This page concerns computing, deterministically and in very small space, the pseudoinverse of the random-walk Laplacian of an Eulerian directed graph. This is the matrix inversion problem behind solving Eulerian Laplacian linear systems.

A directed graph is *Eulerian* if the indegree of every vertex equals its outdegree. For a digraph $G$ on $n$ vertices, let $A$ be its adjacency matrix ($A_{ij}$ is the number of edges from $j$ to $i$) and $D$ the diagonal matrix of outdegrees. The random-walk (transition) matrix is $W=AD^{-1}$, so $W_{ij}$ is the probability that a random step from $j$ leads to $i$. The *random-walk Laplacian* of $G$ is $L=I-W$. Since $L$ is not invertible, its *pseudoinverse* $L^+$ is used: it acts as an inverse on $\mathrm{Image}(L)$ and is zero on the orthogonal complement of $\mathrm{Image}(L)$. $N$ is the input length, $\widetilde{O}(\log N)$ denotes $O(\log N\cdot(\log\log N)^{O(1)})$, and $\varepsilon=1/\mathrm{poly}(N)$ means that the additive error $\varepsilon$ may be any desired inverse-polynomial accuracy.

**Theorem.** There is a deterministic algorithm using space $\widetilde{O}(\log N)$, where $N$ is the input length, that, given an Eulerian directed graph $G$ with random-walk Laplacian $L=I-W$, outputs a matrix whose entries differ from those of $L^+$ by at most an additive $\varepsilon=1/\mathrm{poly}(N)$. That is, it inverts Eulerian Laplacian matrices deterministically in space $\widetilde{O}(\log N)$.

## Proof sketch

A notion of spectral approximation for Eulerian graphs preserved under powering lets a derandomized-squaring sequence serve as a preconditioner, and the inverse is computed in $\widetilde{O}(\log N)$ space by a recursive preconditioned Richardson iteration, building on the undirected space-efficient Laplacian solver of Murtagh et al.

## Depends on

None.

## Proof depends on

- [Spectral approximation of graphs](../../../GraphTheory/algebraic-graph-theory/part-02/spectral-sparsification/spectral-approximation-of-graphs.md)

## Sources

- AmirMahdi Ahmadinejad, Jonathan Kelner, Jack Murtagh, John Peebles, Aaron Sidford and Salil Vadhan, "High-precision Estimation of Random Walks in Small Space", FOCS (2020), arXiv:1912.04524, Theorem thm:EulerianLaplacians-intro (informal) and Theorem thm:space_main.
