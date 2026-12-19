# Exact weighted single-source shortest paths in near-optimal CONGEST rounds

Can exact single-source shortest paths in a weighted undirected network with $n$ vertices and hop-diameter $D$ be computed in $\tilde O(\sqrt{n} + D)$ rounds of the CONGEST model, matching the known $\tilde\Omega(\sqrt{n} + D)$ lower bound?

Let $G = (V, E)$ be a connected simple undirected graph with $n$ vertices and unweighted hop-diameter $D$, and let $w : E \to \{1, 2, \dots, W\}$ be integer edge weights with $W \le n^{c}$ for a fixed constant $c$. In the CONGEST model each vertex knows its identifier, its incident edges and their weights, and in each synchronous round sends a message of $O(\log n)$ bits over each incident edge. A source $s \in V$ is marked, and the task is for every vertex $v$ to output $\mathrm{dist}_w(s, v)$, the minimum total weight of an $s$-$v$ path, with probability at least $1 - 1/n$. The question asks whether there is an algorithm and a constant $a$ such that, for all such inputs, the number of rounds is at most

$$
T(n, D) \le (\sqrt{n} + D) \log^{a} n .
$$

## What would settle it

An algorithm meeting the bound $(\sqrt{n} + D)\,\mathrm{polylog}(n)$ for exact distances on every weighted graph would settle the question positively, since the matching lower bound is known. A negative answer would require a lower bound for exact single-source distances that exceeds $(\sqrt{n} + D)\,\mathrm{polylog}(n)$ on some family of weighted graphs, which would separate exact from approximate shortest paths in CONGEST.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. The lower bound $\tilde\Omega(\sqrt{n} + D)$ holds for exact single-source shortest paths and even for approximations, by the techniques that also give the minimum spanning tree lower bound ([MST lower bound](../../distributed-execution-models/congested-clique-algorithms/congest-mst-sqrt-n-lower-bound.md)). Elkin gave the first sublinear exact algorithm, with $O((n \log n)^{5/6})$ rounds for $D = O(\sqrt{n \log n})$; Ashvinkumar et al. report $(n^{2/5} D^{2/5} + \sqrt{n} + D)\, n^{o(1)}$ rounds using the best known exact algorithms, which matches the lower bound up to the $n^{o(1)}$ factor when $D \le n^{1/4}$ or $D \ge n^{2/3}$. The analogous question for exact weighted global minimum cut was answered by Dory, Efron, Mukhopadhyay and Nanongkai, who give an exact $\tilde O(\sqrt{n} + D)$-round algorithm.

## Depends on

- [The CONGEST model of distributed computing](../deterministic-network-decomposition/the-congest-model.md)

## Proof depends on

None.

## Sources

- M. Elkin, "Distributed Exact Shortest Paths in Sublinear Time", STOC 2017, arXiv:1703.01939v3.
- A. Das Sarma, S. Holzer, L. Kor, A. Korman, D. Nanongkai, G. Pandurangan, D. Peleg, R. Wattenhofer, "Distributed Verification and Hardness of Distributed Approximation", SIAM Journal on Computing 41(5) (2012), arXiv:1011.3049.
- V. Ashvinkumar, A. Bernstein, N. Cao, C. Grunau, B. Haeupler, Y. Jiang, D. Nanongkai, H. H. Su, "Parallel, Distributed, and Quantum Exact Single-Source Shortest Paths with Negative Edge Weights", arXiv:2303.00811v2.
- M. Dory, Y. Efron, S. Mukhopadhyay, D. Nanongkai, "Distributed Weighted Min-Cut in Nearly-Optimal Time", STOC 2021, arXiv:2004.09129v2.
