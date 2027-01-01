# Orlin's theorem: strongly polynomial $O(|V||E|)$ maximum flow algorithm

The maximum $s$-$t$ flow problem on directed networks with arbitrary nonnegative real capacities can be solved in strongly polynomial time $O(|V||E|)$.

**Theorem (Orlin, 2013).** Let $G = (V, E, c)$ be a directed flow network with $n = |V|$ vertices, $m = |E|$ arcs ($m \ge n$), arbitrary nonnegative real capacities $c : E \to \mathbb{R}_{\ge 0}$, and distinct source/sink vertices $s, t \in V$. Then a maximum $s$-$t$ flow can be computed deterministically in strongly polynomial time

$$
O(n m)
$$

(specifically, Orlin's algorithm runs in time $O(nm)$ whenever $m = O(n^{16/15 - \varepsilon})$ and $O(n^2 / \log n)$ when $m = O(n)$, and combined with King, Rao, and Tarjan (1994) for $m = \Omega(n^{1 + \varepsilon})$ yields $O(nm)$ for all densities).

## Depends on

- [Max-flow min-cut theorem for arc networks](../../../../GraphTheory/matchings-and-flows/network-flows/flows-on-arc-networks/arc-max-flow-min-cut.md)

## Proof depends on

- [Correctness of Dinitz's algorithm](dinitz-algorithm-correctness.md)

## Expansion

Formalize capacity-scaling phases with abundant arcs (arcs whose residual capacity exceeds $2n \Delta$ where $\Delta$ is the current scaling parameter) and compact contracted networks obtained by identifying strongly connected components of abundant arcs. Prove Orlin's improvement-phase machinery: (1) maintaining the dynamically contracted abundant-arc network in $O(nm)$ total time; (2) executing $O(m / \ell)$ rounds of excess-scaling push-relabel on compact networks with parameter $\ell$; and (3) combining with King–Rao–Tarjan (1994) for dense graphs to yield $O(nm)$ strongly polynomial time across all edge densities.

## Sources

- J. B. Orlin, "Max flows in $O(nm)$ time, or better", *Proceedings of the 45th Annual ACM Symposium on Theory of Computing (STOC 2013)*, 765–774.
- V. King, S. Rao, and R. Tarjan, "A faster deterministic maximum flow algorithm", *Journal of Algorithms* 17(3) (1994), 447–474.
