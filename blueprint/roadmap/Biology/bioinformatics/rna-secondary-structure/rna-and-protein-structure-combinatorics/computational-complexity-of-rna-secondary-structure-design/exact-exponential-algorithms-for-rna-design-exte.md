# Exact exponential algorithms for RNA design extension

This page is about exact algorithms that decide RNA Design Extension in the Watson–Crick energy model. It asks how their running time and space depend on the length of the target structure and on the number of positions whose base is not prescribed.

**Setting.** An RNA sequence is a word over $\{A,C,G,U\}$; a pseudoknot-free secondary structure of length $n$ is a well-parenthesized word over $\{(,),\cdot\}$, matching parentheses being paired bases. In the **Watson–Crick energy model**, a sequence folds into the structures that maximize the number of nested pairs, where only complementary pairs $A$–$U$ and $C$–$G$ may pair. A target structure $S$ is **designable** if some sequence has $S$ as its unique optimal structure. **RNA Design Extension**: given $S$ and a partial labeling prescribing the bases at some positions, decide whether the labeling extends to a sequence whose unique optimal fold is $S$. Here $n$ is the length of the input structure $S$, and the unlabeled positions are those whose base the partial labeling does not prescribe.

**Theorem.** RNA Design Extension can be solved in time $\sqrt3^{\,n}\,n^{O(1)}$, and in time $2^s\,n^{O(1)}$ where $s$ is the number of unlabeled positions, both in polynomial space.

## Expansion

The structure tree of $S$ has one node for each pair of matching parentheses and one for each unpaired position. Its parent–child relation is given by nesting, and a virtual root sits above them. A motif $m_5$ is a node of degree more than 4, and a motif $m_{3\circ}$ is a node with at least one unpaired child and degree greater than 2. Designable structures avoid these two forbidden families of local motifs (from earlier work of Haleš et al.), which bounds the branching of the structure tree; for instance the virtual root has at most four children, and a search over labelings of the tree then gives the stated bounds.

## Sources

- Édouard Bonnet, Paweł Rzążewski and Florian Sikora, "Designing RNA Secondary Structures is Hard", arXiv:1710.11513 (2017), Section 4 (Algorithmic results), Theorem thm:algo, <https://doi.org/10.48550/arXiv.1710.11513>.
