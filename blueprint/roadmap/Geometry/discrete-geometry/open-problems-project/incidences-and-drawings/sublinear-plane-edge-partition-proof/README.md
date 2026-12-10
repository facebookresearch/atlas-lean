# From crossing families to a sublinear plane-edge partition saving

Separate the [crossing-family estimate](large-crossing-families-in-planar-point-sets.md) from its [application to plane-edge partitions](sublinear-saving-for-plane-edge-partitions.md). The first is Pach, Rubin and Tardos's theorem about arbitrary planar point sets in general position. The second uses the [plane-tree partition from a crossing family](../plane-tree-partitions-from-crossing-families/crossing-family-plane-tree-partition.md) to convert the size of a crossing family into a saving in the number of parts. No assumption about the ratio of the largest and smallest interpoint distances is needed.

- [Large crossing families in planar point sets](large-crossing-families-in-planar-point-sets.md)
- [A sublinear saving in plane partitions of complete geometric graphs](sublinear-saving-for-plane-edge-partitions.md)

## Separating the two sets of endpoints

For nonempty separated finite sets $A$ and $B$ (their convex hulls are disjoint), put $x<_{B}y$ for distinct points $x,y\in A$ when $B$ lies strictly to the left of the line directed from $x$ to $y$. Define $<_{A}$ on $B$ in the same way. Lemma 2.2 of Pach–Rubin–Tardos shows that these are strict partial orders. If $x<_{B}y$ and $z<_{A}w$, the segments $xz$ and $yw$ cross. A line through a pair incomparable under $<_{B}$ meets the convex hull of $B$.

Write $\iota(A,<_{B})$ for the number of unordered incomparable pairs in $A$. For $|A|=|B|=M$, the pair is $\varepsilon$-avoiding when $\iota(A,<_{B})+\iota(B,<_{A})\leq\varepsilon M^2$ (Definition 3.1). The first selection uses a line arrangement and equal-sized groups of sites inside convex cells. A line through two sites of one group can create an incomparable pair only for groups in its zone, which controls the number of such pairs. Lemma 3.3 gives the separated groups with an avoidance bound; the complete graph also provides all edges between them.

## Ordered blocks with crossings independent of representatives

Lemma 2.1 extracts ordered equal-sized blocks from a partial order with few incomparable pairs. In Lemma 3.4 the orders on $A$ and $B$ produce blocks $C_1,C_2,\dots$ and $D_1,D_2,\dots$ in which every element of an earlier block precedes every element of a later one. Thus, for pairs of block indices increasing in both coordinates, each segment across the first block pair crosses every segment across the second, independently of the representatives chosen. This conclusion is **between** block pairs, not between all segments within a single block pair.

Avoidance must hold again with respect to the smaller sets at the next step. Claim 3.5 limits how many opposite blocks can keep a given pair incomparable. Lemma 3.4 then counts the block pairs that meet its requirements and finds a chain of them in the order on the two indices. This is why selecting corresponding blocks arbitrarily does not suffice.

## Recursion for the complete geometric graph

In Lemma 3.7, write $K_s=8^{\binom{s}{2}}$, $M_s=9^sK_s$ and $\varepsilon_s=2^{-3s-11}$ for $s\geq1$. Separated sets of size $M_s$ forming an $\varepsilon_s$-avoiding pair yield $K_s$ pairwise crossing edges. At $s=1$ one edge suffices. At step $s>1$ the block lemma gives $b_s=8^{s-1}$ pairs with sets of size $M_{s-1}=M_s/(9b_s)$ and avoidance parameter $\varepsilon_{s-1}$. Apply the induction within each pair. Every edge picked in one pair crosses every edge picked in another, giving $b_sK_{s-1}=K_s$ in total.

The proof of Theorem 1.1(i) takes the least $s$ for which the input does not contain $K_s$ pairwise crossing segments. It contains $K_{s-1}$, so $s=O(\sqrt{\log n})$. The absence of a suitable pair of sets of size $M_s$ and Lemma 3.3 give $n\leq 2^{O(s)}K_s$: for the complete graph the edge-density parameter in that lemma is bounded below by a positive constant for $n\geq 3$. Since $K_s/K_{s-1}=8^{s-1}$, the found family has size at least $n/2^{O(\sqrt{\log n})}$. The use of completeness removes the need to preserve a varying edge-density parameter in the recursion. It is not the dense-geometric-graph estimate in Theorem 1.1(ii).

## Sources

- J. Pach, N. Rubin, and G. Tardos, [*Planar point sets determine many pairwise crossing segments*](https://doi.org/10.1016/j.aim.2021.107779), *Advances in Mathematics* 386 (2021), 107779, Theorem 1.1(i); [author copy](https://cs.nyu.edu/~pach/publications/CrossingAdvances092919.pdf), §§2–3, in particular Lemmas 2.1–2.3 and 3.3–3.4, Claim 3.5, and Lemma 3.7 and the following proof (pp. 12–13).
- T. Antić, M. Balko, and B. Vogtenhuber, [*Crossing and Non-Crossing Families*](https://doi.org/10.4230/LIPIcs.GD.2025.19), GD 2025, Theorem 1 and §1.1, for the application to the partition bound.
