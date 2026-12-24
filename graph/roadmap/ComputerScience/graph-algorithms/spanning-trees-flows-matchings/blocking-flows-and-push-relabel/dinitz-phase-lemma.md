# Dinitz phase lemma

Let $c$ be natural-number capacities on the ordered pairs of the vertex set $V = \{0, \ldots, n-1\}$, with source $s$ and sink $t$. For a real arc matrix $f$ on $V$, write $r_f(u,v) = c(u,v) - f(u,v) + f(v,u)$ for the residual capacities, $N_f$ for the residual network of the arcs $(u,v)$ with $r_f(u,v) > 0$, and $d_f(v) \in \mathbb{N} \cup \{\infty\}$ for the fewest arcs of a walk from $s$ to $v$ in $N_f$, with $d_f(v) = \infty$ when there is no such walk. The level network $L_f$ keeps the arcs $(u,v)$ of $N_f$ with $d_f(u)$ finite and $d_f(v) = d_f(u) + 1$, with capacity $r_f(u,v)$. A real arc matrix $g$ is a blocking flow of $L_f$ when $f$ is a [feasible](../../../../GraphTheory/matchings-and-flows/network-flows/max-flow-min-cut-theorem/is-feasible-flow.md) $s$–$t$ flow for $c$, $g$ is a feasible $s$–$t$ flow for the capacities of $L_f$, and every simple $s$–$t$ path of $L_f$ has an arc $(u,v)$ with $g(u,v)$ equal to its capacity in $L_f$ ([Level networks and blocking flows](level-networks-and-blocking-flows.md)). The augmentation of $f$ by $g$ with cancellation of antiparallel flow is $f'(u,v) = \max(0, f(u,v) + g(u,v) - f(v,u) - g(v,u))$.

1. If $d_f(t)$ is finite and $g$ is a blocking flow of $L_f$, then $d_{f'}(t) > d_f(t)$, where $d_{f'}(t)$ may be $\infty$.
2. Let $f_0, f_1, \ldots$ and $g_0, g_1, \ldots$ be real arc matrices on $V$ and $T$ a natural number such that, for every $k < T$, $d_{f_k}(t)$ is finite, $g_k$ is a blocking flow of $L_{f_k}$ and $f_{k+1}$ is the augmentation of $f_k$ by $g_k$ with cancellation. Then $d_{f_T}(t) \ge d_{f_0}(t) + T$, and $T \le |V| - 1$.

For $T = 0$, part 2 has no hypothesis left. The set $V$ is nonempty, since it contains $s$. If $s = t$, no $g$ is a blocking flow, so part 1, and part 2 with $T \ge 1$, have no instance.

## Sources

- E. A. Dinic, "Algorithm for Solution of a Problem of Maximum Flow in Networks with Power Estimation", Soviet Mathematics Doklady 11, 1970.
- A. Schrijver, "Combinatorial Optimization: Polyhedra and Efficiency", Springer, 2003.
- A. Schrijver, "A Course in Combinatorial Optimization", lecture notes, CWI and University of Amsterdam, PDF of 23 March 2017, §4.4: Proposition 3 (p. 66) and Corollary 4.5a (p. 68) give part 1 for one phase from the zero flow, with a blocking flow (one that no larger flow dominates) on the arcs of the shortest $s$–$t$ paths; the proof of Theorem 4.4 (p. 66) bounds the residual distance of the sink by $|V| - 1$. The count of phases in part 2 is not stated there as a separate result.
