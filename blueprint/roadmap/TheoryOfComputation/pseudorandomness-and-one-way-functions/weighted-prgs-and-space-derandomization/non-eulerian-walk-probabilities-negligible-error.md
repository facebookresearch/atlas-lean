# Non-Eulerian walk probabilities, negligible error

This page compares the space needed to estimate random-walk probabilities on arbitrary directed graphs, not necessarily Eulerian, when the allowed error is smaller than every inverse polynomial in the input length.

Let $G$ be a directed graph, $u,v$ vertices of $G$ and $t$ a length. A $t$-step random walk from $u$ starts at $u$ and, at each of $t$ steps, follows an edge chosen uniformly at random among the edges leaving the current vertex. The task is to output the probability that a $t$-step random walk from $u$ ends at $v$ within additive error $\varepsilon$. A digraph is Eulerian when the in-degree of every vertex equals its out-degree, and non-Eulerian otherwise. $N$ is the length of the input, and $\varepsilon=1/N^{\omega(1)}$ means that $\varepsilon$ is smaller than $1/N^{c}$ for every constant $c$. The previous best bounds for this problem were randomized space $O(\log N)$ (Aleliunas et al.) and deterministic space $O(\log^{3/2}N)$ (Saks–Zhou), both valid for arbitrary digraphs.

**Theorem.** The random-walk estimation algorithm of Ahmadinejad, Kelner, Murtagh, Peebles, Sidford and Vadhan also improves on both for non-Eulerian digraphs when $\varepsilon=1/N^{\omega(1)}$: on arbitrary directed graphs it estimates the probability that a $t$-step random walk from $u$ ends at $v$ within additive error $\varepsilon$ in less randomized space than the randomized algorithm of Aleliunas et al. and in less deterministic space than the deterministic algorithm of Saks–Zhou.

## Depends on

- [Probability of an event for a random walk on a regular graph](../../../GraphTheory/graph-families-and-operations/expander-graphs/walk-prob.md)

## Proof depends on

None.

## Sources

- AmirMahdi Ahmadinejad, Jonathan Kelner, Jack Murtagh, John Peebles, Aaron Sidford and Salil Vadhan, "High-precision Estimation of Random Walks in Small Space", FOCS (2020), arXiv:1912.04524 — Theorem thm:GeneralPowers-intro (Section 1); formal version Theorem thm:arbitrary_powers, Section "Estimating Random Walk Probabilities".
