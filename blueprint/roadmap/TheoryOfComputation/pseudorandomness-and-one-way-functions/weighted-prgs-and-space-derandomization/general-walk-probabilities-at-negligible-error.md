# General walk probabilities at negligible error

This page concerns estimating the probability that a random walk of a given length on an arbitrary, not necessarily Eulerian, directed graph started at one vertex ends at another vertex, when the required additive error is negligible. It asks how the space needed compares with the classical randomized and deterministic algorithms.

A *$t$-step random walk from $u$* in a directed graph $G$ starts at $u$ and, at each of $t$ steps, moves along an outgoing edge of the current vertex chosen uniformly at random (counting multiplicities). A directed graph is *Eulerian* if the indegree of every vertex equals its outdegree, and *non-Eulerian* digraphs are those without this property. $N$ is the input length, $\mathrm{poly}(N)$ denotes a quantity bounded by a polynomial in $N$, and $\varepsilon$ is the allowed additive error. $\varepsilon=1/N^{\omega(1)}$ means that $\varepsilon$ is negligible, that is, smaller than every inverse polynomial in $N$. For arbitrary digraphs and $\varepsilon=1/\mathrm{poly}(N)$, the best previous bounds were randomized space $O(\log N)$ (Aleliunas et al.) and deterministic space $O(\log^{3/2}N)$ (Saks–Zhou).

**Theorem.** For an arbitrary directed graph $G$, vertices $u,v$, a length $t\le\mathrm{poly}(N)$ and an additive error $\varepsilon$, the probability that a $t$-step random walk from $u$ ends at $v$ can be estimated within $\varepsilon$ by a randomized algorithm and by a deterministic algorithm whose space improves on the randomized algorithm of Aleliunas et al. and on the deterministic algorithm of Saks–Zhou in the negligible-error regime. The algorithm also improves on both for non-Eulerian digraphs when $\varepsilon=1/N^{\omega(1)}$.

## Depends on

- [Probability of an event for a random walk on a regular graph](../../../GraphTheory/graph-families-and-operations/expander-graphs/walk-prob.md)

## Proof depends on

None.

## Sources

- AmirMahdi Ahmadinejad, Jonathan Kelner, Jack Murtagh, John Peebles, Aaron Sidford and Salil Vadhan, "High-precision Estimation of Random Walks in Small Space", FOCS (2020), arXiv:1912.04524, Theorem thm:GeneralPowers-intro (informal) and Theorem thm:arbitrary_powers.
