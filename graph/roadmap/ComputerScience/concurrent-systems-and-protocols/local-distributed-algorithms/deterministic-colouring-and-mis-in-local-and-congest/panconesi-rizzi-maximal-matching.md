# Deterministic maximal matching and $(2\Delta-1)$-edge colouring in $O(\Delta + \log^* n)$ rounds

On an n-node network of maximum degree Δ with identifiers from a range of size polynomial in n, a forest decomposition computed in one round lets a deterministic distributed algorithm find a maximal matching and a proper (2Δ − 1)-edge colouring in O(Δ + log* n) rounds, and a (Δ+1)-vertex colouring and a maximal independent set in O(Δ² + log* n) rounds.

**Theorem (Panconesi and Rizzi, 2001).** Let $G = (V, E)$ be a finite simple graph with $n \ge 2$ vertices and maximum degree $\Delta \ge 1$, viewed as a synchronous message-passing network in the LOCAL model: every vertex is a processor with a distinct identifier from $\{1, \dots, N\}$ with $N \le n^{c}$ for a constant $c$ (the $\log^*$ term below is really $\log^* N$, which is $\log^* n + O(1)$ in this range; identifiers cannot be replaced by global ranks in $\{1, \dots, n\}$ at no cost, since computing ranks is not a local operation, while the forest colouring step uses the bit representation of identifiers), and in each round every processor receives the messages of its neighbours, computes locally and sends messages to its neighbours; complexity is the number of rounds. Then there are deterministic distributed algorithms that compute

1. a maximal matching of $G$ (a set $M \subseteq E$ of pairwise disjoint edges such that every edge of $E$ shares an endpoint with an edge of $M$) in $O(\Delta + \log^* n)$ rounds;
2. a proper edge colouring of $G$ with at most $2\Delta - 1$ colours (edges sharing an endpoint receive distinct colours) in $O(\Delta + \log^* n)$ rounds;
3. a proper vertex colouring of $G$ with $\Delta + 1$ colours, and a maximal independent set of $G$, in $O(\Delta^2 + \log^* n)$ rounds.

The constants hidden in the $O(\cdot)$ depend only on $c$; in particular for fixed $\Delta$ the round complexity is $O(\log^* n)$. Running the $\Delta$ forest colourings in parallel, a message carries at most $\Delta$ colours of $O(\log N)$ bits, so messages of $O(\Delta \log n)$ bits suffice.

## Expansion

The algorithms start from a forest decomposition. Every vertex $w$ ranks its incident edges with distinct numbers in $\{1, \dots, \deg w\}$ (for instance by decreasing identifier of the other endpoint), and edge $uv$ receives the rank given by its endpoint of larger identifier. For each $i \le \Delta$, every vertex has at most one incident rank-$i$ edge to a neighbour with smaller identifier, because it gave distinct ranks to such edges; call that neighbour its *parent* in forest $F_i$. Identifiers strictly increase from parent to child, so $F_i$ is a rooted forest. All these forests are $3$-vertex-coloured in parallel by Cole–Vishkin colour reduction on identifiers followed by shift-down, in $O(\log^* N)$ rounds.

For a maximal matching, the forests are processed one at a time; inside a $3$-coloured forest $F_i$, for each colour $c = 1, 2, 3$ in turn, every still unmatched vertex $x$ of colour $c$ that has a still unmatched child in $F_i$ picks one such child $y$ and the pair $xy$ joins the matching. No vertex is matched twice in a step: a child has a unique parent, and a picked child $y$ is adjacent to $x$ in $F_i$, so it has a colour different from $c$ and does not pick in the same step. After the three steps no edge of $F_i$ has two unmatched endpoints: if parent $x$ and child $y$ were both unmatched at the end, then at the step of $x$'s colour $y$ was an unmatched child of the unmatched vertex $x$, so $x$ would have picked some child. Since every edge lies in some $F_i$, after all forests the matching is maximal; this takes $O(1)$ rounds per forest, so $O(\Delta)$ rounds after the colouring. For the edge colouring, the edges of forest $F_i$ whose parent endpoint has colour $c$ form vertex-disjoint stars, and the star centres colour their edges from $\{1, \dots, 2\Delta - 1\}$ avoiding previously coloured edges, which is possible because an edge meets at most $2\Delta - 2$ other edges. For the vertex colouring, the forests are merged one at a time, recolouring the union with $\Delta + 1$ colours in $O(\Delta)$ rounds per forest, and a maximal independent set is read off a $(\Delta + 1)$-colouring in $\Delta + 1$ further rounds.

Key unstated prerequisites needed before this node is ready for formalization:

- Deterministic $3$-colouring of rooted forests whose vertices know their parent, in $O(\log^* n)$ rounds (used on all forests of the decomposition simultaneously).
- The forest-decomposition lemma: the rank classes, oriented by identifiers, are forests of rooted arborescences, and there are at most $\Delta$ of them.
- Correctness of the three-colour-class matching step on a $3$-coloured arborescence (the matching is maximal in the forest restricted to unmatched vertices).
- The counting fact that an edge of a graph of maximum degree $\Delta$ meets at most $2\Delta - 2$ other edges, and the colour-shrinking step from a proper $k$-colouring to a proper $(\Delta+1)$-colouring in $k - \Delta - 1$ rounds.

## Depends on

- [The LOCAL model](../../distributed-execution-models/the-local-model.md)
- [Proper edge coloring](../../../../GraphTheory/graph-coloring/part-01/edge-coloring/is-proper-edge-coloring.md)

## Proof depends on

- [The LOCAL model](../../distributed-execution-models/the-local-model.md)
- [Proper edge coloring](../../../../GraphTheory/graph-coloring/part-01/edge-coloring/is-proper-edge-coloring.md)
- [Cole–Vishkin coloring in O(log* n) rounds](../colevishkin-coloring-in-o-log-n-rounds.md)

## Sources

- Alessandro Panconesi and Romeo Rizzi, "Some simple distributed algorithms for sparse networks", *Distributed Computing* 14(2), 2001, 97–100, [https://doi.org/10.1007/pl00008932](https://doi.org/10.1007/pl00008932) (results listed in Section 1).
- Alessandro Panconesi and Romeo Rizzi, "Some Simple Distributed Algorithms for Sparse Networks", Technical Report DIT-02-0039, Department of Information and Communication Technology, University of Trento, 2001, [https://iris.unitn.it/retrieve/5e26bc37-e596-4d93-9ffc-b039332a917e/39.pdf](https://iris.unitn.it/retrieve/5e26bc37-e596-4d93-9ffc-b039332a917e/39.pdf) (Claim 2.1, Fact 3.1, Theorem 3.1, Theorem 3.2 and Section 4, Algorithms 1–4).
