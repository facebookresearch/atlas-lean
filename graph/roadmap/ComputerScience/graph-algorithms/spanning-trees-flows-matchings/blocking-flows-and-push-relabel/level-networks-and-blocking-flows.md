# Level networks and blocking flows

Let $N$ be a flow network on the vertices $0, \dots, n-1$ with natural-number capacities $c(u, v)$ on all ordered pairs, a source $s$ and a sink $t$, and let $f$ be a real arc matrix. The *residual capacity* of $(u, v)$ is $r(u, v) = c(u, v) - f(u, v) + f(v, u)$: unused forward capacity plus cancellation of reverse flow. Let $d(v)$ be the fewest arcs on a path from $s$ to $v$ that uses only arcs of positive residual capacity, with no finite value when $v$ cannot be reached.

The **level network** $L_f$ has exactly the arcs $u \to v$ with $r(u, v) > 0$, finite $d(u)$ and $d(v)$, and $d(v) = d(u) + 1$. Its capacity is $r(u, v)$ on those arcs and $0$ on every other pair. Every such ascending arc is kept, whether or not it lies on a path to the sink.

A real arc matrix $g$ is a **blocking flow** of the level network of $f$ if

- $f$ is a [feasible](../../../../GraphTheory/matchings-and-flows/network-flows/max-flow-min-cut-theorem/is-feasible-flow.md) $s$–$t$ flow for $c$,
- $g$ is a feasible $s$–$t$ flow for the capacities of $L_f$, and
- every simple $s$–$t$ path in $L_f$ (a sequence of distinct vertices from $s$ to $t$ whose consecutive pairs are arcs of $L_f$) contains an arc $(u, v)$ with $g(u, v)$ equal to its capacity in $L_f$.

Feasibility means conservation at every vertex other than $s$ and $t$, and a value between $0$ and the capacity on every ordered pair. If $L_f$ has no $s$–$t$ path, only the two feasibility conditions remain. If $s = t$, the path consisting of $s$ alone has no arc, so no $g$ is blocking.

## Sources

- E. A. Dinic, "Algorithm for Solution of a Problem of Maximum Flow in Networks with Power Estimation", Soviet Mathematics Doklady 11, 1970.
- A. Schrijver, "Combinatorial Optimization: Polyhedra and Efficiency", Springer, 2003.
