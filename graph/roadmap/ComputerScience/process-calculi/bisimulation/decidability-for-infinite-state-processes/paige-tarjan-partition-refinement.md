# Paige–Tarjan: relational coarsest partition in $O(n + m \log n)$ time

The coarsest partition stable under a relation and refining a given partition is computable in $O(n + m \log n)$ time, for $n$ elements and $m$ related pairs, by always splitting with respect to the smaller half of a block; applied to labelled systems this computes strong bisimilarity.

**Theorem (Paige and Tarjan, 1987).** Let $U$ be a finite set with $n \ge 2$ elements, $E \subseteq U \times U$ a relation with $m$ pairs, given as an explicit list of pairs, and $P$ a partition of $U$. For $B \subseteq U$ let $E^{-1}(B) = \{ x \mid (x, y) \in E \text{ for some } y \in B \}$. A partition $Q$ of $U$ is *stable* with respect to $E$ if for all blocks $B, B'$ of $Q$, either $B \subseteq E^{-1}(B')$ or $B \cap E^{-1}(B') = \emptyset$. The *relational coarsest partition problem* asks for the coarsest partition of $U$ that refines $P$ and is stable with respect to $E$; it exists and is unique. It can be solved on a random-access machine in time $O(n + m \log n)$ and space $O(n + m)$. Consequently, for a finite labelled transition system with $n \ge 2$ states and $m$ transitions, each given explicitly with its label, strong bisimilarity, which is the coarsest partition of the states stable with respect to every transition relation $\xrightarrow{a}$, can be computed in time $O((n + m) \log (n + m))$. (For $n \le 1$ there is at most one block and the answer is trivial; the bound with $n \ge 2$ keeps every logarithm at least $1$, including when $m = 0$.)

## Expansion

The naive algorithm splits blocks against arbitrary splitters until the partition is stable, which costs $O(mn)$. Paige and Tarjan maintain, besides the current partition $Q$, a coarser partition $X$ of compound blocks with $Q$ stable with respect to every block of $X$. In each round a compound block $S$ of $X$ is split by choosing a block $B \subseteq S$ of $Q$ with $|B| \le |S|/2$, and $Q$ is refined three-way with respect to $B$ and $S \setminus B$ using counts of the number of $E$-successors of each element inside each compound block, so that only the edges into $B$ are scanned. Each element lies in a splitter at most $\log_2 n + 1$ times because the chosen half at least halves, giving the $O(m \log n)$ bound; the term $O(n)$ pays for reading $P$ and initializing the data structures when $m < n$.

For the labelled consequence, replace each transition $s \xrightarrow{a} t$ by a fresh node $e$ with edges $s \to e \to t$, take the initial partition separating the original states from the transition nodes and the transition nodes by label, and solve the unlabelled problem on $n + m$ nodes and $2m$ edges. In the coarsest stable partition, transition nodes are grouped by label and target block, and two states are in the same block exactly when they are strongly bisimilar.

Key unstated prerequisites needed before this node is ready for formalization:

- Partitions with the refinement order, stability, and existence and uniqueness of the coarsest stable refinement.
- The characterization of strong bisimilarity on a finite labelled transition system as the limit of naive partition refinement.
- The data structures: doubly linked block lists, the compound-block partition, and per-element successor counts.
- The halving argument charging each element $O(\log n)$ times, and the reduction from labelled to unlabelled refinement.

## Depends on

- [One round of naive partition refinement for strong bisimilarity](../../partition-refinement-for-strong-bisimilarity/refine-step.md)
- [Correctness of naive partition refinement for strong bisimilarity](../../partition-refinement-for-strong-bisimilarity/refine-iter-card-iff-hom-bisimilarity.md)

## Proof depends on

- [One round of naive partition refinement for strong bisimilarity](../../partition-refinement-for-strong-bisimilarity/refine-step.md)
- [Correctness of naive partition refinement for strong bisimilarity](../../partition-refinement-for-strong-bisimilarity/refine-iter-card-iff-hom-bisimilarity.md)
- [Naive partition refinement stabilizes after as many rounds as there are states](../../partition-refinement-for-strong-bisimilarity/refine-iter-stabilizes.md)

## Sources

- R. Paige and R. E. Tarjan, "Three partition refinement algorithms", SIAM Journal on Computing 16(6) (1987), 973–989, [https://doi.org/10.1137/0216062](https://doi.org/10.1137/0216062) (the relational coarsest partition problem and its $O(m \log n)$-time, $O(m + n)$-space algorithm; the paper's other two problems, lexicographic sorting and double lexical ordering, are not stated here).
