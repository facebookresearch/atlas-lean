# Exact algorithms for RNA Design Extension

This page asks how fast one can decide, better than by trying all labelings, whether a partial labeling of a pseudoknot-free secondary structure extends to an RNA sequence that folds uniquely into that structure in the Watson–Crick energy model.

**Setting.** An RNA sequence is a word over $\{A,C,G,U\}$; a pseudoknot-free secondary structure of length $n$ is a well-parenthesized word over $\{(,),\cdot\}$, matching parentheses being paired bases. In the **Watson–Crick energy model**, a sequence folds into the structures that maximize the number of nested pairs, where only complementary pairs $A$–$U$ and $C$–$G$ may pair. **RNA Design Extension**: given a target structure $S$ of length $n$ and a partial labeling prescribing the bases at some positions, decide whether the labeling extends to a sequence whose unique optimal fold is $S$. The **unlabeled positions** are the positions of $S$ whose base the partial labeling does not prescribe. The **structure tree** of $S$ has one node for each pair of matching parentheses and one for each unpaired position, with children ordered and given by nesting, under an added virtual root.

**Theorem.** RNA Design Extension can be solved in time $\sqrt3^{\,n}\,n^{O(1)}$, and in time $2^s\,n^{O(1)}$ where $s$ is the number of unlabeled positions, both in polynomial space.

## Expansion

For the exponential algorithms, designable structures avoid two forbidden families of local motifs ($m_5$, a node of degree more than 4, and $m_{3\circ}$, a node with at least one unpaired child and degree greater than 2, from earlier work of Haleš et al.), which bounds the branching of the structure tree; for instance the virtual root has at most four children, and a search over labelings of the tree then gives the stated bounds.

## Sources

- Édouard Bonnet, Paweł Rzążewski and Florian Sikora, "Designing RNA Secondary Structures is Hard", arXiv:1710.11513 (2017), Section 4 (Algorithmic results), Theorem thm:algo, <https://doi.org/10.48550/arXiv.1710.11513>.
