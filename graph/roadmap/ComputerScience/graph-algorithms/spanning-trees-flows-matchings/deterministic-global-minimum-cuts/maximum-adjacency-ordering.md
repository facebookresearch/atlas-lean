# Maximum adjacency orderings

Let $V$ be a finite set with $n + 2$ elements, $n \ge 0$, and $f$ a real set function on $V$ that is symmetric, $f(S) = f(V \setminus S)$ for every $S \subseteq V$, and [submodular](../../../approximation-algorithms/maximum-n-times-coverage/is-submodular.md). An ordering $v_1, \dots, v_{n+2}$ of $V$ is a **maximum adjacency (MA) ordering** with **pendent pair** $(u, w)$ if $(u, w) = (v_{n+1}, v_{n+2})$, its last two vertices in that order, and for all $i \le j$, with $P_i = \{v_1, \dots, v_{i-1}\}$,

$$
f(P_i \cup \{v_i\}) - f(\{v_i\}) \le f(P_i \cup \{v_j\}) - f(\{v_j\}),
$$

that is, each $v_i$ minimizes $f(P_i \cup \{v\}) - f(\{v\})$ among the vertices $v = v_i, \dots, v_{n+2}$ not yet ordered. At the first step all these scores are $0$, so the first vertex is arbitrary, and ties are allowed.

## Related topics

- [Maximum adjacency equals maximum prefix weight for graph cuts](is-maximum-adjacency-ordering-cut-capaci.md): for a weighted graph, with symmetric nonnegative weights and $f$ the cut capacity $f(X) = w(\delta(X))$, the MA orderings are those in which each $v_i$ maximizes the total weight of edges to $P_i$ among the remaining vertices.

## Sources

- M. Stoer and F. Wagner, "A Simple Min-Cut Algorithm", Journal of the ACM 44(4), 1997.
- M. Queyranne, "Minimizing Symmetric Submodular Functions", Mathematical Programming 82, 1998.
