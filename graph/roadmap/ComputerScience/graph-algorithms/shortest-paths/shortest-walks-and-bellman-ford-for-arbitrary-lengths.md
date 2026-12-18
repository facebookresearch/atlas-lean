# Shortest walks without negative circuits and the Bellman–Ford method

Let $D = (V, A)$ be a finite directed graph with $n = |V|$ vertices and arc lengths $l : A \to \mathbb{R}$, the length of a walk being the sum of the lengths of its arcs, and suppose that every directed circuit of $D$ has nonnegative length. Let $s \in V$.

1. For every vertex $t$ such that $D$ has a walk from $s$ to $t$, there is an $s$–$t$ walk of minimum length, and one such walk is a path. For $t = s$ the trivial walk, of length $0$, is one.
2. Define $f_0, f_1, \dots, f_n : V \to \mathbb{R} \cup \{\infty\}$ by $f_0(s) = 0$, $f_0(v) = \infty$ for $v \ne s$, and, for $k < n$,

    $$
    f_{k+1}(v) = \min\Bigl(f_k(v),\ \min_{(u, v) \in A} \bigl(f_k(u) + l(u, v)\bigr)\Bigr).
    $$

    Then for every $k \le n$ and every $v \in V$, $f_k(v)$ is the minimum length of an $s$–$v$ walk with at most $k$ arcs, or $\infty$ if there is none. In particular $f_n(v)$ is the length of a shortest $s$–$v$ walk, and $f_n(v) = \infty$ exactly when $D$ has no $s$–$v$ walk.
3. For rational lengths $l : A \to \mathbb{Q}$ and every $t \in V$, recording for each $v$ the vertex $u$ through which $f_{k+1}(v)$ was last lowered, the computation above finds a shortest $s$–$t$ path, when one exists, in $O(|V|(|A|+1))$ unit-cost arithmetic and bookkeeping operations.

## Depends on

None.

## Proof depends on

None.

## Remarks

Other pages state these related results. [Bellman-Ford succeeds exactly when no negative cycle is reachable](bellman-ford-algorithm/bellman-ford-returns-distances-iff.md) and [Bellman-Ford makes exactly $n \cdot |E|$ relaxation checks](bellman-ford-algorithm/bellman-ford-relaxation-checks-eq-mul.md) state a formalized Bellman–Ford variant for integer weights, and [A feasible price function exists exactly when the graph has no negative cycle](near-linear-negative-weight-sssp/feasible-potential-iff-no-negative-cycle.md) gives potentials from shortest-path distances for real weights.

## Sources

- A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, CWI and University of Amsterdam, version of 23 March 2017, <https://homepages.cwi.nl/~lex/files/dict.pdf>, §1.3, pp. 12–14: Theorem 1.9 and its proof (item 1), the recursion (15), Theorem 1.10 and the statement before it that $f_n(v)$ is the shortest $s$–$v$ walk length (item 2), and Corollary 1.10a with the predecessor construction before it (item 3). The case $t = s$ of item 1 follows from Theorem 1.9, since the only $s$–$s$ path is the trivial one.
