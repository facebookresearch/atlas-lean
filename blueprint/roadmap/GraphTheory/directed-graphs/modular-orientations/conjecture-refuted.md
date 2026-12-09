# Negation of Jaeger's modular orientation conjecture, as a statement

There exist an integer $k \ge 1$ and a
finite multigraph (loops and parallel edges allowed) with at least two vertices, in which every
partition of the vertices into two nonempty sets is crossed by at least $4k$ edges, such that no
orientation of the edges makes the indegree minus the outdegree of every vertex divisible by
$2k + 1$.

Han, Li, Wu and Zhang (J. Combin. Theory Ser. B 131 (2018) 1-11) construct, for every $k \ge 3$,
a $4k$-edge-connected graph with no circular $(2+1/k)$-flow, equivalently no modulo $(2k+1)$
orientation.

As of 7 December 2026, the Lean statement `conjecture_refuted` is proved in this library (Lean 4,
Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).
The published counterexamples are in M. Han, J. Li, Y. Wu and C.-Q. Zhang, Counterexamples to
Jaeger's circular flow conjecture, J. Combin. Theory Ser. B 131 (2018), 1–11, doi
10.1016/j.jctb.2018.01.002.

## Sources

- Daniel W. Cranston and Jiaao Li, Circular flows in planar graphs, SIAM J. Discrete Math. (2020), arXiv:1812.09833, https://arxiv.org/abs/1812.09833.
