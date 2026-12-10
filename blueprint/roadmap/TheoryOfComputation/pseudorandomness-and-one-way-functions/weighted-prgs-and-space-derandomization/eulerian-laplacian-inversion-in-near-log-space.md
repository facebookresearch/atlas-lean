# Eulerian Laplacian inversion in near-log space

This page concerns the space a deterministic algorithm needs to compute the pseudoinverse of the random-walk Laplacian of an Eulerian directed graph. This is the linear-algebra problem behind high-precision estimation of random walks in small space.

An Eulerian directed graph $G$ is a directed graph in which the in-degree of every vertex equals its out-degree. Its random-walk (transition) matrix $W$ has entry $W_{ij}$ equal to the number of edges from $j$ to $i$ divided by the out-degree of $j$, that is, the probability that a random step from $j$ leads to $i$. The Eulerian Laplacian matrix (random-walk Laplacian) of $G$ is $L=I-W$. Since $L$ is not invertible, it is inverted through its pseudoinverse $L^+$, which acts as an inverse on $\mathrm{Image}(L)$ and is zero on the orthogonal complement of $\mathrm{Image}(L)$. $N$ is the length of the input, $\mathrm{poly}(N)$ denotes a quantity bounded by a polynomial in $N$, and $\widetilde{O}(\log N)$ denotes $O(\log N\cdot(\log\log N)^{O(1)})$.

**Theorem.** There is a deterministic algorithm that, given an Eulerian digraph $G$, inverts Eulerian Laplacian matrices deterministically in space $\widetilde{O}(\log N)$: it outputs a matrix whose entries differ from the pseudoinverse $L^+$ of the random-walk Laplacian $L=I-W$ of $G$ by at most an additive $\varepsilon=1/\mathrm{poly}(N)$.

## Proof sketch

A notion of spectral approximation for Eulerian graphs preserved under powering lets a derandomized-squaring sequence serve as a preconditioner, and the inverse is computed in $\widetilde{O}(\log N)$ space by a recursive preconditioned Richardson iteration, building on the undirected space-efficient Laplacian solver of Murtagh et al.

## Depends on

None.

## Proof depends on

- [Spectral approximation of graphs](../../../GraphTheory/algebraic-graph-theory/part-02/spectral-sparsification/spectral-approximation-of-graphs.md)

## Sources

- AmirMahdi Ahmadinejad, Jonathan Kelner, Jack Murtagh, John Peebles, Aaron Sidford and Salil Vadhan, "High-precision Estimation of Random Walks in Small Space", FOCS (2020), arXiv:1912.04524 — Theorem thm:EulerianLaplacians-intro (Section 1); formal version Theorem thm:space_main, Section "Space-Efficient Eulerian Laplacian Solver".
