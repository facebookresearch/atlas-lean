# Minimum spanning trees with $\tilde O(D + \sqrt{n})$ rounds and $\tilde O(m)$ messages simultaneously

In the KT0 CONGEST model, a randomized Las Vegas algorithm computes a minimum spanning tree in Õ(D + √n) rounds with Õ(m) messages, both with high probability, matching the time and message lower bounds at once; one graph family forces both lower bounds for Monte Carlo algorithms.

**Theorem (Pandurangan, Robinson and Scquizzato, 2019).** Consider a connected undirected weighted network $G = (V, E, w)$ with $n$ nodes, $m$ edges and unweighted diameter $D$, with distinct edge weights polynomially bounded in $n$. Nodes have unique identifiers and initially know only their own identifier and the weights of their incident edges, attached to distinct ports, but not the identities of their neighbours (the KT0 model); communication is synchronous and in each round a node may send $O(\log n)$ bits over each incident edge (the CONGEST model). Here $\tilde O(f)$ and $\tilde\Omega(f)$ mean $O(f \cdot \mathrm{polylog}\, f)$ and $\Omega(f / \mathrm{polylog}\, f)$, the polylogarithm being taken in the size parameter $f$ itself, as in the source; since $\sqrt n \le D + \sqrt n \le 2n$ and $n - 1 \le m \le n^2$, factors polylogarithmic in $D + \sqrt n$ or in $m$ are polylogarithmic in $n$, while a factor $\mathrm{polylog}\, D$ alone would not be (for example when $D = 2$).

1. (Theorem 2) There is a randomized Las Vegas algorithm, which always outputs the minimum spanning tree of $G$, that with high probability terminates within $\tilde O(D + \sqrt{n})$ rounds and exchanges $\tilde O(m)$ messages, both bounds holding on the same event of high probability.
2. (Theorem 3) There is a constant $c > 0$ such that for all $n$, $m$ and $D$ with $cn \le m \le n^2/c$ and $c \log n \le D \le n/c$, there is a class of graphs with $\Theta(n)$ nodes, $\Theta(m)$ edges and diameter $\Theta(D)$ (the source states the parameters as $n$ nodes and $m$ edges with $n \le m \le n^2$ and $D = \Omega(\log n)$; exact values are attained only up to the constant-factor rounding of its construction) on which every distributed minimum-spanning-tree algorithm with error probability at most $\varepsilon$, for any sufficiently small constant $\varepsilon > 0$, requires both $\Omega(m)$ messages and $\tilde\Omega(D + \sqrt{n})$ time in expectation in the KT0 model, even if nodes have unique identifiers and know $n$. Both bounds are forced on the same class of graphs, which is what makes the upper bound simultaneously optimal; the bound applies to Monte Carlo algorithms, and hence to Las Vegas ones.

In the KT1 model, in which nodes initially know their neighbours' identifiers, the $\Omega(m)$ message bound does not hold for general (non-comparison-based) algorithms: King, Kutten and Thorup construct an MST with $\tilde O(n)$ messages there.

## Expansion

The algorithm first runs Controlled-GHS, a synchronous Borůvka-type fragment merging with controlled fragment growth, implemented with $\tilde O(m)$ messages in $\tilde O(\sqrt{n})$ rounds, which leaves at most $\sqrt{n}$ base fragments of diameter $O(\sqrt{n})$. Instead of collecting the inter-fragment edges at a root (which costs $\Theta(n^{3/2})$ messages), it keeps merging fragments Borůvka-style along minimum-weight outgoing edges. When $D = O(\sqrt{n})$ or few fragments remain, merging uses a breadth-first-search tree; otherwise it uses a hierarchy of sparse neighbourhood covers, computed by a randomized Las Vegas construction, to find communication-efficient paths inside merged fragments, so that the merging phases together cost $\tilde O(D + \sqrt{n})$ rounds and $\tilde O(m)$ messages with high probability.

The lower bound combines the Peleg–Rubinovich and Das Sarma et al. construction, with $\Theta(\sqrt{n})$ slow paths and a highway path of length $D$ (time bound via the communication complexity of set disjointness), with a dumbbell construction of Kutten et al. whose switch edges inside a regular graph of logarithmic diameter force $\Omega(m)$ messages (message bound via symmetry breaking).

Key unstated prerequisites needed before this node is ready for formalization:

- The cut property for minimum-weight outgoing edges and the halving of the number of fragments in each Borůvka phase.
- Controlled-GHS with $\tilde O(m)$ messages and its bounds on the number and diameter of base fragments.
- Sparse neighbourhood covers and their randomized distributed construction, with depth and sparsity bounds.
- The simulation argument from CONGEST algorithms to two-party protocols, the randomized lower bound for set disjointness, and the message lower bound for broadcast on dumbbell graphs.

## Depends on

- [The CONGEST model of distributed computing](../../local-distributed-algorithms/deterministic-network-decomposition/the-congest-model.md)
- [Minimum spanning trees via graphs on the whole vertex set](../../../graph-algorithms/spanning-trees-flows-matchings/minimum-weight-outgoing-edges-and-mst-uniqueness/is-minimum-spanning-tree-iff.md)

## Proof depends on

- [The CONGEST model of distributed computing](../../local-distributed-algorithms/deterministic-network-decomposition/the-congest-model.md)
- [Minimum spanning trees via graphs on the whole vertex set](../../../graph-algorithms/spanning-trees-flows-matchings/minimum-weight-outgoing-edges-and-mst-uniqueness/is-minimum-spanning-tree-iff.md)
- [With distinct weights every MOE lies in every MST](../../../graph-algorithms/spanning-trees-flows-matchings/minimum-weight-outgoing-edges-and-mst-uniqueness/moe-in-every-mst.md)
- [Component halving in Borůvka's algorithm](../../../graph-algorithms/spanning-trees-flows-matchings/boruvka-halving.md)
- [Minimum spanning trees in $O(D + \sqrt{n}\,\log^* n)$ rounds of CONGEST](kutten-peleg-fast-mst.md)
- [MST and verification require $\tilde\Omega(\sqrt{n} + D)$ rounds in CONGEST](congest-mst-sqrt-n-lower-bound.md)
- [Randomized communication complexity of disjointness](../../../../TheoryOfComputation/communication-complexity/randomized-communication-protocols/rand-complexity-disj-fn-ge.md)

## Sources

- Gopal Pandurangan, Peter Robinson and Michele Scquizzato, "A Time- and Message-Optimal Distributed Algorithm for Minimum Spanning Trees", *ACM Transactions on Algorithms* 16(1), 2019, 1–27, [https://doi.org/10.1145/3365005](https://doi.org/10.1145/3365005) (abstract).
- Gopal Pandurangan, Peter Robinson and Michele Scquizzato, "A Time- and Message-Optimal Distributed Algorithm for Minimum Spanning Trees", arXiv version, [https://arxiv.org/abs/1607.06883v3](https://arxiv.org/abs/1607.06883v3) (Section 1.1 for the model; Theorem 2 for the algorithm; Theorem 3 for the lower bound; Section 2 for the algorithm outline; Section 4 for the lower-bound construction).
