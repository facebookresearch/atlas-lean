# Universal optimality of Dijkstra's algorithm

Haeupler, Hladík, Rozhoň, Tarjan and Tětek proved that Dijkstra's algorithm, run with a heap having the working-set property, is universally optimal for ordering vertices by distance: on every fixed graph its worst case over weights is within a constant factor of the best possible algorithm's worst case.

**Theorem (Haeupler, Hladík, Rozhoň, Tarjan and Tětek, 2024).** In the *distance ordering problem* the input is a directed graph $G = (V, E)$ with a source $s$ from which every vertex is reachable, given by adjacency lists, together with positive real edge weights $w$, and the output is the list of the vertices sorted by their distance from $s$. Work in the comparison–addition model, in which weights are accessed only by comparisons and additions. For a priority queue and an element $x$ inserted at time $t_0$ and extracted at time $t_1$, let $|W_x|$ be the maximum, over times $t \in [t_0, t_1]$, of the number of elements present at time $t$ that were inserted at or after $t_0$ (so $x$ itself is counted and $|W_x| \ge 1$). A priority queue has the *working-set property* if Insert, FindMin and DecreaseKey take $O(1)$ amortized time and ExtractMin of an element $x$ takes $O(1 + \log |W_x|)$ amortized time (the source's Definitions 1.3–1.4). For an algorithm $A$ and a graph $(G, s)$ let $T_A(G, s)$ be the supremum, over all positive weightings $w$, of the running time of $A$ on $(G, s, w)$, and of its expected running time if $A$ is randomized. Then such a priority queue exists, and Dijkstra's algorithm implemented with it satisfies: there is an absolute constant $C$ such that for every deterministic or randomized algorithm $A$ that correctly solves distance ordering and every $(G, s)$,

$$
T_{\mathrm{Dijkstra}}(G, s) \le C \cdot \big( T_A(G, s) + |V| + |E| \big).
$$

The statement concerns distance ordering, the sorted output; it does not assert universal optimality for computing the distances alone.

## Expansion

The upper bound charges each extract-min of Dijkstra's algorithm to the logarithm of its working set and each insertion, FindMin and DecreaseKey to $O(1)$, so the total cost is $O(m + n + \sum_x \log |W_x|)$; constant-time DecreaseKey is essential, since Dijkstra may perform $\Theta(m)$ of them. The lower bound shows that every correct algorithm on the fixed graph must, for a suitably chosen weighting, distinguish at least $\exp(\Omega(\sum_x \log |W_x|))$ possible outputs: the weights are chosen so that the exploration of Dijkstra's algorithm corresponds to a family of linear extensions of a partial order defined by the graph, and the number of these linear extensions is bounded below by an entropy argument. Since a comparison-based algorithm needs time at least the binary logarithm of the number of distinguishable outputs, the two bounds match up to constants. The paper also constructs a heap with the working-set property, from Fibonacci-heap-like components.

A formal development needs the working-set heap and its amortized analysis, the information-theoretic lower bound in the comparison–addition model, and the entropy bound relating working sets to linear extensions.

Key unstated prerequisites needed before this node is ready for formalization:

- Correctness of Dijkstra's algorithm for positive weights, and the cost bound in terms of the priority-queue operations it performs.
- A priority queue with the working-set property in the sense of Definitions 1.3–1.4 of the source (constant amortized Insert, FindMin and DecreaseKey) and its amortized analysis.
- The decision-tree lower bound: an algorithm in the comparison–addition model that distinguishes $N$ outputs needs $\Omega(\log N)$ comparisons in the worst case.
- Counting linear extensions of a partial order through the working-set structure of a Dijkstra exploration (entropy lower bound).

## Depends on

None.

## Proof depends on

- [Dijkstra's algorithm with a Fibonacci heap in O(m + n log n) word-RAM time](dijkstra-fibonacci-heap-word-ram.md)

## Sources

- B. Haeupler, R. Hladík, V. Rozhoň, R. E. Tarjan and J. Tětek, "Universal optimality of Dijkstra via beyond-worst-case heaps", 2024 IEEE 65th Annual Symposium on Foundations of Computer Science (FOCS 2024), 2099–2130, [https://doi.org/10.1109/focs61266.2024.00125](https://doi.org/10.1109/focs61266.2024.00125) (Definitions 1.3–1.4 (working-set property) and Theorem 1.2 (universal optimality of Dijkstra's algorithm for distance ordering), in Section 1).
