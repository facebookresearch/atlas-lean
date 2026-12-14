# Goel–Kapralov–Khanna perfect matchings in regular bipartite graphs

Goel, Kapralov and Khanna find a perfect matching in a $d$-regular bipartite graph with $n$ vertices on each side in $O(n \log n)$ time, independent of $d$, by finding each augmenting path with a truncated random walk; randomization is essential, as deterministic algorithms need $\Omega(nd)$ time.

**Theorem (Goel, Kapralov and Khanna, 2013).** Let $d \ge 1$ and $n \ge 1$ be integers and let $G = (P \cup Q, E)$ be a $d$-regular bipartite graph without parallel edges with $|P| = |Q| = n$ (so $d \le n$ and $|E| = nd$), given in adjacency-array form: for every vertex an array listing its $d$ neighbours, each entry readable in constant time, so that a uniformly random incident edge can be sampled in constant time. There is a randomized algorithm that always outputs a perfect matching of $G$ and whose running time is $O(1)$ if $n = 1$ and

$$
O(n \log n)
$$

for $n \ge 2$, both in expectation and with high probability, independently of $d$ (the input is not read in full). For $d$-regular bipartite multigraphs the same bound holds when the multigraph is given in the representation with additional data-layout guarantees described in Section 5 of the source; plain adjacency arrays with arbitrary multiplicities are not covered. The source also shows that, for the range of $d$ stated there, every deterministic algorithm in this access model needs $\Omega(nd)$ time in the worst case.

## Expansion

By König's theorem a $d$-regular bipartite multigraph has a perfect matching, and by Berge's lemma a matching of size $n - k$ can be enlarged along an augmenting path. Given a partial matching $M$, the algorithm forms an auxiliary directed graph in which unmatched edges go from $P$ to $Q$ and each matched edge is contracted into a step back from $Q$ to $P$, with a source joined to the free vertices of $P$ and a sink joined from the free vertices of $Q$, and performs a random walk from the source until it hits the sink, discarding cycles to obtain an augmenting path. The key lemma bounds the expected hitting time, when $k$ vertices of each side are free, by $O(1 + n/k)$ steps (using regularity through a flow/cut argument), so the total expected time is $\sum_{k=1}^{n} O(1 + n/k) = O(n \log n)$; truncating long walks and restarting yields the high-probability bound. The lower bound is an adversary argument against deterministic probing of the adjacency arrays.

A formalization needs König's existence theorem, Berge's augmenting path lemma, the hitting-time bound for the auxiliary walk and the harmonic-sum calculation.

Key unstated prerequisites needed before this node is ready for formalization:

- König's theorem: a $d$-regular bipartite multigraph with $d \ge 1$ has a perfect matching (indeed a decomposition into $d$ perfect matchings).
- Berge's lemma: a matching is maximum if and only if it has no augmenting path.
- Hitting-time lemma: in the auxiliary graph with $k$ free vertices per side, the expected number of steps of the random walk from the source to the sink is $O(n/k)$.
- Concentration for sums of independent truncated geometric-type running times, for the high-probability bound.

## Depends on

- [König's edge coloring theorem for regular bipartite multigraphs](../../../GraphTheory/graph-coloring/part-01/edge-coloring/k-nig-s-edge-coloring-theorem-for-regula.md)

## Proof depends on

- [König's edge coloring theorem for regular bipartite multigraphs](../../../GraphTheory/graph-coloring/part-01/edge-coloring/k-nig-s-edge-coloring-theorem-for-regula.md)
- [Berge's lemma](../../../GraphTheory/matchings-and-flows/berge-s-lemma/berge.md)

## Sources

- A. Goel, M. Kapralov and S. Khanna, "Perfect matchings in $O(n \log n)$ time in regular bipartite graphs", SIAM Journal on Computing 42(3) (2013), 1392–1404, [https://doi.org/10.1137/100812513](https://doi.org/10.1137/100812513) (Theorem 1 and Section 2 (simple graphs with adjacency arrays), Section 5 (multigraphs and their representation), and the deterministic $\Omega(nd)$ lower bound as stated in the introduction).
