# Feasible and maximum flows for a global cardinality constraint on a fixed value set

Let $C = \mathrm{GCC}(X, (l_i), (u_i))$ be a [global cardinality constraint](global-cardinality-constraint.md) on $k \ge 1$
variables $X$ over the fixed value set $V$ of size $d \ge 1$, each value $a_i$ having integer bounds $l_i \le u_i$ on its
number of occurrences. We adapt Régin’s value network to the fixed set $V$, retaining even values absent from every domain. The network $N(C)$ has a source $s$, a sink $t$, a vertex for each variable and each
value, and the arcs

- $(a, x)$ for every value $a$ of the domain of $x$, with lower bound $0$ and capacity $1$;
- $(s, a_i)$ for every value $a_i$, with lower bound $l_i$ and capacity $u_i$;
- $(x, t)$ for every variable $x$, with lower bound $0$ and capacity $1$;
- $(t, s)$, with lower bound $0$ and capacity $\infty$.

So $N(C)$ is the value network $G(C)$ with its arcs reversed and the roles of $s$ and $t$ exchanged, the variable arcs
$(x, t)$ carrying bounds $[0, 1]$ in place of $[1, 1]$, and the return arc $(t, s)$ added. Let $\delta$ be its number of
arcs, and write $l$ and $c$ for the lower bounds and capacities. A *flow* on $N(C)$ is a function $f$ on the arcs with
$0 \le f \le c$ and conservation at every vertex (a circulation); it is *feasible* if also $f \ge l$, and its *value* is
$f(t, s)$. A *maximum flow* is a feasible flow of largest value. For a flow $f$, the residual graph $R(f)$ has an arc $(u, v)$ of residual capacity
$c(u, v) - f(u, v)$ when $f(u, v) < c(u, v)$, and an arc $(v, u)$ of residual capacity $f(u, v) - l(u, v)$ when
$f(u, v) > l(u, v)$. An *augmentation* for an arc $(y, x)$ with $f(y, x) < c(y, x)$ finds a simple path $p$ from $x$ to $y$ in
$R(f)$ that does not contain $(x, y)$ and, with $\mathrm{res}(p)$ the least residual capacity of an arc of $p$, adds $\min(\mathrm{res}(p), c(y, x) - f(y, x))$ to $f(y, x)$ and to the arcs of $p$
traversed forward, subtracting it from those traversed backward. The augmenting path method starts from the zero flow;
while some arc $(y, x)$ has $f(y, x) < l(y, x)$, it augments for that arc, and stops with no feasible flow if no such path
exists; then, from the feasible flow obtained, it augments for $(t, s)$, along paths from $s$ to $t$ that do not contain
$(s, t)$, until none exists.

Assume that the domains are listed explicitly, that vertices and arcs are indexed and held in adjacency lists, and that
arithmetic and comparisons on flow values, bounds and $\infty$ cost $O(1)$ each. Then this method finds a maximum flow from
$s$ to $t$ in $N(C)$, or proves that none exists, in $O(k \delta)$ time, which is $O(k^2 d)$, each path being found by a
breadth-first search in $O(\delta + k + d)$ time: each augmentation for an arc below its lower bound lowers the total
deficit by at least $1$. We extend the count in Corollary 1 to arbitrary total lower quotas: the amount of quota met,
$\sum_i\min(f(s,a_i),l_i)$, increases by at least $1$ per repair and is bounded by both $\sum_i l_i$ and the total flow
out of $s$, which is at most $k$. Thus at most $\min(\sum_i l_i,k)$ repairs succeed,
and the maximum flow needs at most $k$ more. In
particular the consistency of $C$, which holds iff $N(C)$ has a maximum flow from $s$ to $t$ of value $k$, is checked in
$O(k \delta)$ time.

## Depends on

- [Global cardinality constraint and its value network](global-cardinality-constraint.md)

## Proof depends on

- [Linear bound on the cost of BFS with parents](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/breadth-first-search/bfs-with-parents-time-le.md): each augmentation is one breadth-first search in the residual graph.
- [Hoffman's circulation theorem](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/hoffman-circulation-theorem.md): its necessity direction gives both the infeasibility certificate when a repair search finds no path and the maximality of the final flow (Régin's Theorem 2).

## Remarks

Régin relates this time bound to the $O(kd)$ size of the network and to the time for checking one difference constraint, and
names Dinic's algorithm as the alternative to try in practice (pp. 213–214).

## Sources

- J.-C. Régin, "Generalized arc consistency for global cardinality constraint", in *Proceedings of the Thirteenth National Conference on Artificial Intelligence (AAAI-96)*, AAAI Press (1996), 209–215, <https://cdn.aaai.org/AAAI/1996/AAAI96-031.pdf>: Definition 2 (the value network) and Proposition 2, p. 212; the residual graph, augmenting paths, Theorem 2, the
  computation of a feasible flow and Corollary 1 with its proof, p. 213; and the remarks after it, pp. 213–214.
