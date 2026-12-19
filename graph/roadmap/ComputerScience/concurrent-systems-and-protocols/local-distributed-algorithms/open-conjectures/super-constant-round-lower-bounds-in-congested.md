# Super-constant round lower bounds for explicit problems in the congested clique

Is there an explicit graph problem, for instance one in NP, that the congested clique with $O(\log n)$-bit messages cannot solve in a constant number of rounds? No super-constant round lower bound is known for any explicit decision problem in this model.

In the congested clique on $n$ nodes, node $i$ initially knows row $i$ of the adjacency matrix of an input graph $G$ on the vertex set $\{1, \dots, n\}$, that is, its incident edges. Computation proceeds in synchronous rounds; in each round every ordered pair of distinct nodes exchanges a message of at most $b = O(\log n)$ bits, and local computation is unbounded. A protocol computes a Boolean function $f_n$ of $n$-vertex graphs in $R$ rounds if after $R$ rounds every node outputs $f_n(G)$. Let $R_b(f_n)$ be the least such $R$ over deterministic protocols. The question asks for an explicit sequence $(f_n)_{n \ge 1}$, for example the characteristic functions of a graph property decidable in polynomial time or in NP, such that

$$
R_{b}(f_n) = \omega(1) \quad \text{for } b = \Theta(\log n),
$$

that is, for every constant $r$ and all sufficiently large $n$, no $r$-round protocol computes $f_n$.

## What would settle it

A proof that some explicit property, uniformly computable in polynomial time or verifiable in NP, requires an unbounded number of rounds with $O(\log n)$-bit messages would answer the question positively. A negative answer would require showing that every such explicit property is computable in $O(1)$ rounds, which, by the simulation results below, would be a statement about the power of constant-depth circuits.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. A counting argument shows that some Boolean function of the input requires $\Omega(n/\log n)$ rounds with $\Theta(\log n)$-bit messages, but that function is not explicit. Drucker, Kuhn and Oshman show that constant-depth circuits with suitable gates can be simulated in the congested clique round by round, so a lower bound of $\alpha \log \log n$ rounds for an explicit function with $\beta \log n$-bit messages, for suitable constants $\alpha, \beta > 0$, would improve the best known lower bounds for constant-depth threshold circuits, and a slowly growing super-constant lower bound with constant-size messages would improve the best known lower bounds for constant-depth circuits with $\mathrm{MOD}_m$ gates for composite $m$ ([the simulation](../../distributed-execution-models/congested-clique-algorithms/congested-clique-lower-bounds-imply-circuit-bounds.md)). Explicit lower bounds are thus a circuit-complexity barrier rather than a routing question: Lenzen's routing delivers any set of messages in which each node sends and receives at most $n$ messages in $O(1)$ rounds ([routing](../../distributed-execution-models/congested-clique-algorithms/congested-clique-constant-round-routing.md)).

## Depends on

- [The congested clique model](../../distributed-execution-models/congested-clique-algorithms/the-congested-clique-model.md)

## Proof depends on

None.

## Sources

- A. Drucker, F. Kuhn, R. Oshman, "On the Power of the Congested Clique Model", PODC 2014, [publication record](https://www.research.ed.ac.uk/en/publications/on-the-power-of-the-congested-clique-model/).
- C. Lenzen, "Optimal Deterministic Routing and Sorting on the Congested Clique", PODC 2013.
