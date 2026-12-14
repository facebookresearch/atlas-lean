# Kierstead–Trotter: online coloring of interval graphs with $3\omega - 2$ colors

Kierstead and Trotter gave an online algorithm that colors every interval graph with clique number $\omega$, presented one interval at a time, with at most $3\omega - 2$ colors, and showed that no deterministic online algorithm can guarantee fewer.

**Theorem (Kierstead–Trotter, 1981).** Closed bounded intervals of the real line are presented one at a time, and each must be assigned a color on arrival, irrevocably and without knowledge of future intervals, so that intersecting intervals receive different colors. The *clique number* of a finite family of intervals is the largest number of its members containing a common point. There is a deterministic online algorithm, which does not need to know $\omega$ in advance, that colors every finite family of clique number at most $\omega$ with at most $3\omega - 2$ colors, for every $\omega \ge 1$. Conversely, for every $\omega \ge 1$ and every deterministic online coloring algorithm there is a finite family of intervals with clique number $\omega$, presented in a suitable order, on which the algorithm uses at least $3\omega - 2$ colors.

## Expansion

The algorithm assigns each arriving interval $I$ a level $\ell(I)$, the smallest $m \ge 1$ such that at every point of $I$ at most $m - 1$ earlier intervals of level at most $m$ overlap. Intervals of level $1$ are pairwise disjoint and receive one common color. For $m \ge 2$, an interval of level $m$ was refused level $m - 1$, so it has a point that lies in at least $m - 1$ earlier intervals of level at most $m - 1$. No other interval of level $m$, earlier or later, contains this point. So no interval of level $m$ is covered by others of its level, and on each side of its point it meets at most one of them. Hence every interval of level $m$ meets at most two other intervals of level $m$, so the intervals of level $m$ induce a graph of maximum degree at most $2$; First-Fit with a palette of $3$ colors reserved for level $m$ colors it online. Since levels never exceed $\omega$, the total is $1 + 3(\omega - 1) = 3\omega - 2$. The lower bound is an adversary strategy that, for a deterministic algorithm, builds nested families of intervals, depending on the colors already used, so as to force new colors while keeping the clique number at $\omega$.

Key unstated prerequisites needed before this node is ready for formalization:

- Interval graphs, clique number of interval families (Helly property of intervals), and online coloring.
- The level decomposition and the lemma that each interval of level $m \ge 2$ intersects at most two other intervals of level $m$.
- First-Fit coloring of graphs of maximum degree $2$ with at most $3$ colors.
- The adversary construction forcing $3\omega - 2$ colors.

## Depends on

- [Interval graphs (real interval model)](../../../TheoryOfComputation/np-completeness/graph-covering-and-domination/graph-completion-problems/is-interval-graph.md)

## Proof depends on

- [Interval graphs (real interval model)](../../../TheoryOfComputation/np-completeness/graph-covering-and-domination/graph-completion-problems/is-interval-graph.md)
- [Adaptive and oblivious adversaries coincide for deterministic strategies](adaptive-equals-oblivious-for-deterministic-strategies.md)

## Sources

- H. A. Kierstead and W. T. Trotter, “An extremal problem in recursive combinatorics”, *Congressus Numerantium* 33 (1981), 143–153 (original paper; proceedings volume without a DOI).
- H. A. Kierstead, “Coloring graphs on-line”, in A. Fiat and G. J. Woeginger (eds.), *Online Algorithms: The State of the Art*, Lecture Notes in Computer Science 1442, Springer (1998), 281–305, [doi:10.1007/bfb0029574](https://doi.org/10.1007/bfb0029574) (survey presentation of the Kierstead–Trotter $3\omega - 2$ algorithm for interval graphs and its matching lower bound, in the section on interval graphs).
