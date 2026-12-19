# Wang-Jiang-Gusfield approximation scheme for tree alignment

Tree alignment, labelling the internal nodes of a given binary phylogeny with sequences so that the total edit cost along edges is minimal, is NP-hard, but for every fixed integer t it can be approximated within the factor 1 + 2/(t+1) in polynomial time.

Let $T$ be a rooted binary tree with $k$ leaves labelled by sequences of length at most $m$ over a finite alphabet, and let the edit cost of substitutions, insertions and deletions be given by a metric on the alphabet extended by a gap symbol, with $D(s,s')$ the resulting edit distance. A tree alignment assigns a sequence $\lambda(v)$ to every internal vertex; its cost is $\sum_{uv\in E(T)}D(\lambda(u),\lambda(v))$, and $\mathrm{OPT}$ is the minimum cost. In a uniformly lifted alignment each internal vertex receives the label of its left child or of its right child, the same choice being made at all vertices of each depth level.

**Theorem (Wang–Jiang–Gusfield, 2000).** Under the hypotheses above (Theorem 4.5 of the source), for every fixed integer $t\ge1$ an algorithm running in time polynomial in the input size (the tree, the leaf sequences and the cost table) outputs a tree alignment $\mathcal A_t$ with

$$
\mathrm{cost}(\mathcal A_t)\le\Big(1+\frac{2}{t+1}\Big)\,\mathrm{OPT}.
$$

The scheme combines uniformly lifted alignments with exact optimization on components of depth about $t$; averaging over the uniform level choices and using the triangle inequality for $D$ already gives a factor $2$ (Theorem 2.1 of the source). It improves the running time of the earlier Wang–Jiang–Lawler scheme.

## Depends on

- [TREE ALIGNMENT (given phylogeny, unit metric) is NP-complete](../../../../TheoryOfComputation/np-completeness/strings-and-puzzles/tree-comparison-and-phylogeny/tree-alignment-unit-metric-np-complete.md)

## Proof depends on

- [The Wagner-Fischer recurrence for general costs](../../../../ComputerScience/string-algorithms/edit-distance-with-general-costs/wagner-fischer-general-costs.md)
- [Edit distance algorithm](../../../../ComputerScience/string-algorithms/edit-distance/edit-distance.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Tree alignment with metric edit costs and its NP-hardness.
2. Lifted alignments and the factor-2 bound from the triangle inequality.
3. Uniformly lifted alignments with exact local optimization and the 1+O(1/t) ratio in polynomial time for fixed t.

## Sources

- [L. Wang, T. Jiang and D. Gusfield, *A More Efficient Approximation Scheme for Tree Alignment*, SIAM Journal on Computing (2000)](https://doi.org/10.1137/s0097539796313507)
