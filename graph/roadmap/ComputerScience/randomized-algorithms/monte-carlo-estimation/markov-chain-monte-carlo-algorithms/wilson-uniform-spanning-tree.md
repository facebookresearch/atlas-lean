# Wilson's algorithm for uniform spanning trees

Wilson's algorithm grows a spanning tree by adding loop-erased random walks until they hit the current tree; it outputs a uniformly random spanning tree, and its expected running time is a mean commute time, which can be far below the cover time.

**Theorem (Wilson, 1996).** Let $G = (V, E)$ be a finite connected undirected multigraph without loops (parallel edges allowed) with positive edge weights $w \colon E \to (0, \infty)$, and fix a root $r \in V$. If $|V| = 1$, the unique spanning tree is the empty tree and the algorithm below outputs it after $0$ walk steps. Otherwise every vertex has positive weighted degree $w(u) = \sum_{e \ni u} w(e)$; let $\pi(u) = w(u) / \sum_{v} w(v)$, and consider the random walk that from $u$ traverses an incident edge $e$ chosen with probability $w(e)/w(u)$ (so it moves to $v$ with probability $P(u, v) = w(u, v)/w(u)$, where $w(u, v)$ is the total weight of the edges joining $u$ and $v$), recording the edge used. For vertices $u, v$ let $E_u \tau_v$ be the expected number of steps for the walk started at $u$ to reach $v$ ($0$ if $u = v$). The algorithm RandomTreeWithRoot starts with the tree $\{r\}$ and, for each vertex $u$ in any fixed order, if $u$ is not yet in the tree, runs the walk from $u$ until it hits the tree and adds the loop-erasure of this walk, as a set of traversed edges, to the tree. It halts with probability $1$ and outputs each spanning tree $T$ of $G$ (a set of edges) with probability

$$
\frac{\prod_{e \in T} w(e)}{\sum_{T'} \prod_{e \in T'} w(e)},
$$

the sum running over all spanning trees $T'$ (uniform when all weights are equal). The expected total number of walk steps is

$$
\sum_{u \in V} \pi(u)\,\big(E_u \tau_r + E_r \tau_u\big).
$$

## Expansion

The proof uses the stack representation: attach to every vertex $u \ne r$ an infinite i.i.d. stack of successors drawn from $P(u, \cdot)$. The top cards define a directed graph; whenever it contains a cycle, pop the cycle (remove the top card of each of its vertices). The cycle-popping lemma states that the set of cycles popped and the final tree do not depend on the order of popping, and the algorithm is one particular popping order (loop erasure pops exactly the cycles the walk closes). Summing over the possible collections of popped colored cycles shows that the final tree is independent of the popped cycles and has probability proportional to $\prod_{u \ne r} P(u, \mathrm{parent}(u))$, which is proportional to $\prod_{e \in T} w(e)$ because $\prod_{u \ne r} w(u)$ does not depend on $T$.

For the running time, the expected number of times the stack of $u$ is used equals the expected number of visits to $u$ by the walk from $u$ before hitting $r$, that is $\pi(u)$ times the commute time between $u$ and $r$; summing over $u$ gives the formula.

Key unstated prerequisites needed before this node is ready for formalization:

- The stack (random successor) representation of the walk and the cycle-popping lemma: popped cycles and the final arborescence are independent of the popping order.
- Loop erasure of a finite path and its identification with cycle popping along the path.
- The Green's function identity: the expected number of visits to $u$ by the walk from $u$ before $\tau_r$ equals $\pi(u)(E_u \tau_r + E_r \tau_u)$.
- Expected hitting times of a finite connected weighted graph as the solution of the first-step equations.

## Depends on

- [First-step equations for hitting times](../../../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/is-hitting-time-solution.md)

## Proof depends on

- [First-step equations for hitting times](../../../../GraphTheory/algebraic-graph-theory/part-01/effective-resistance-and-electrical-networks/is-hitting-time-solution.md)

## Sources

- D. B. Wilson, "Generating random spanning trees more quickly than the cover time", Proceedings of the Twenty-Eighth Annual ACM Symposium on Theory of Computing (STOC 1996), 296–303, [https://doi.org/10.1145/237814.237880](https://doi.org/10.1145/237814.237880) (the correctness theorem for RandomTreeWithRoot via cycle popping and the expected running time as the mean commute time between the root and a stationary random vertex, stated and proved in the main sections).
