# A feasible and maximum flow of the global cardinality value network by augmenting paths

Let $C$ be a [global cardinality constraint](global-cardinality-constraint.md) on the $k = |X(C)|$ variables $X(C)$, with
value set $D(C)$ of size $d$, each value $a_i$ having integer bounds $l_i \le c_i$ on its number of occurrences. Régin's
*value network* $N(C)$ has a source $s$, a sink $t$, a vertex for each variable and each value, and the arcs

- $(a, x)$ for every value $a$ of the domain of $x$, with lower bound $0$ and capacity $1$;
- $(s, a_i)$ for every value $a_i$, with lower bound $l_i$ and capacity $c_i$;
- $(x, t)$ for every variable $x$, with lower bound $0$ and capacity $1$;
- $(t, s)$, with lower bound $0$ and capacity $\infty$.

Let $\delta$ be its number of arcs. For a flow $f$, the residual graph $R(f)$ has an arc $(u, v)$ of residual capacity
$c(u, v) - f(u, v)$ when $f(u, v) < c(u, v)$, and an arc $(v, u)$ of residual capacity $f(u, v) - l(u, v)$ when
$f(u, v) > l(u, v)$. An *augmentation* for an arc $(y, x)$ with $f(y, x) < c(y, x)$ finds a simple path $p$ from $x$ to $y$ in
$R(f)$ that does not contain $(x, y)$ and adds $\min(\mathrm{res}(p), c(y, x) - f(y, x))$ to $f(y, x)$ and to the arcs of $p$
traversed forward, subtracting it from those traversed backward. The augmenting path method starts from the zero flow;
while some arc $(y, x)$ has $f(y, x) < l(y, x)$, it augments for that arc, and stops with no feasible flow if no such path
exists; then, from the feasible flow obtained, it augments for $(t, s)$, along paths from $s$ to $t$ that do not contain
$(s, t)$, until none exists.

Then this method finds a maximum flow from $s$ to $t$ in $N(C)$, or proves that none exists, in $O(k \delta)$ time, which is
$O(k^2 d)$, each path being found by a breadth-first search in $O(\delta + k + d)$ time: the feasible flow needs at most
$\sum_i l_i \le k$ augmentations (if $\sum_i l_i > k$ there is no solution), and the maximum flow at most $k$ more. In
particular the consistency of $C$, which holds iff $N(C)$ has a maximum flow from $s$ to $t$ of value $k$, is checked in
$O(k \delta)$ time.

## Depends on

- [Global cardinality constraint and its value network](global-cardinality-constraint.md)

## Proof depends on

- [Linear bound on the cost of BFS with parents](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/breadth-first-search/bfs-with-parents-time-le.md): each augmentation is one breadth-first search in the residual graph.

## Remarks

The source's claims beyond the statement above. Régin adds: "This complexity is good in regard to the space complexity
($O(kd)$) and to the complexity obtained to check the consistency of one difference constraint ($O(kd\sqrt k)$)", and: "For
our problem, indeed, no other algorithm leads to a complexity lower than $O(\delta k)$. However, Dinic's algorithm
(Dinic 1970) should give the best results in pratice" (p. 214).

## Sources

- J.-C. Régin, "Generalized arc consistency for global cardinality constraint", in *Proceedings of the Thirteenth National Conference on Artificial Intelligence (AAAI-96)*, AAAI Press (1996), 209–215, <https://cdn.aaai.org/AAAI/1996/AAAI96-031.pdf>: Definition 2 (the value network) and Proposition 2, p. 212; the residual graph, augmenting paths, Theorem 2, the
  computation of a feasible flow and Corollary 1 with its proof, p. 213; and the remarks after it, pp. 213–214.
