# Polynomial-Time Polylogarithmic Approximation for Directed Steiner Tree

Does there exist a polynomial-time algorithm that approximates the directed Steiner tree problem within a polylogarithmic factor? Such factors are known in quasi-polynomial time, while polynomial-time algorithms are only known to achieve $O(k^{\varepsilon})$ for every fixed $\varepsilon>0$.

An instance is a finite digraph $G=(V,A)$ with $|V|=n$, arc costs $c:A\to\mathbb{Q}_{\ge0}$, a root $r\in V$ and a terminal set $K\subseteq V\setminus\{r\}$ of size $k\ge1$, such that every terminal is reachable from $r$. A feasible solution is a set $F\subseteq A$ containing a directed path from $r$ to every $t\in K$; its cost is $c(F)=\sum_{a\in F}c_a$, and $\mathrm{OPT}$ is the least cost. The question: are there a constant $C$ and a polynomial-time (possibly randomized) algorithm whose output has cost at most

$$
(\log n)^{C}\cdot\mathrm{OPT}
$$

on every instance? Polynomial time means time polynomial in $n$ and the encoding length of the costs.

## What would settle it

A polynomial-time $(\log n)^{O(1)}$-approximation would answer the question positively. A hardness result ruling out ratio $(\log n)^{C}$ for every constant $C$ under a standard assumption would settle it negatively; the known hardness $\Omega(\log^{2-\varepsilon}n)$ does not rule it out.

## Status

As of 2026-12-12, Charikar, Chekuri, Cheung, Dai, Goel, Guha and Li, and Grandoni, Laekhanukit and Li, leave polynomial-time polylogarithmic approximation open in the versions cited; this page does not certify its present status. Charikar et al. give an $O(k^{\varepsilon})$-approximation in polynomial time for every fixed $\varepsilon>0$ and an $O(\log^2k)$-approximation in quasi-polynomial time. Grandoni, Laekhanukit and Li give an $O(\log^2k/\log\log k)$-approximation in quasi-polynomial time and show it is tight for quasi-polynomial-time algorithms under standard assumptions. Halperin and Krauthgamer prove that no polynomial-time algorithm achieves ratio $O(\log^{2-\varepsilon}n)$ unless NP has quasi-polynomial-time randomized algorithms. NP-completeness already holds for [planar acyclic digraphs with equal weights](../../../../TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/planar-restrictions-of-path-and-tree-problems/directed-steiner-tree-planar-acyclic-np.md).

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Charikar, C. Chekuri, T.-Y. Cheung, Z. Dai, A. Goel, S. Guha and M. Li, "Approximation algorithms for directed Steiner problems", Journal of Algorithms 33(1) (1999), [http://chekuri.cs.illinois.edu/papers/dir-steiner-talg.pdf](http://chekuri.cs.illinois.edu/papers/dir-steiner-talg.pdf).
- F. Grandoni, B. Laekhanukit and S. Li, "$O(\log^2k/\log\log k)$-approximation algorithm for directed Steiner tree: a tight quasi-polynomial-time algorithm", Proceedings of the 51st ACM Symposium on Theory of Computing (STOC 2019); arXiv:1811.03020v1, [https://arxiv.org/abs/1811.03020v1](https://arxiv.org/abs/1811.03020v1).
- E. Halperin and R. Krauthgamer, "Polylogarithmic inapproximability", Proceedings of the 35th ACM Symposium on Theory of Computing (STOC 2003).
