# Pattern-avoidance conjecture for binary search trees, as a statement to prove.

The *pattern-avoidance conjecture* (Chalermsook, Goswami, Kozma, Mehlhorn and Saranurak, FOCS 2015) asserts that for every fixed permutation $\pi$ there is a constant $c_\pi$ such that every $\pi$-avoiding permutation access sequence $X \in S_n$, served from any initial tree, satisfies $\mathrm{OPT}(X) \le c_\pi\, n$, i.e. pattern-avoiding inputs have $O(1)$ optimal amortized cost per access.

## Expansion

Statement prerequisites:

- [Classical pattern containment in a sequence](../../../../Combinatorics/permutations/permutation-patterns/cyclic-pattern-avoiding-stack-sorting/contains-pattern-seq.md)
- [The binary search tree access model](../dynamic-optimality/the-binary-search-tree-access-model.md)

## Remarks

The source's claims beyond the statement above. According to the abstract of Berendsohn, Kozma and Opler (STOC 2024), Chalermsook, Goswami, Kozma, Mehlhorn and Saranurak conjectured that an optimal binary search tree (BST) has constant amortized search cost on every pattern-avoiding search sequence, and the paper settles the conjecture with a tight $O(1)$ bound. The abstract adds that any candidate online BST, such as splay trees or greedy trees, would have to match this optimum, while the analyses available so far give only superconstant bounds.

## Sources

- Parinya Chalermsook, Mayank Goswami, László Kozma, Kurt Mehlhorn, Thatchaphol Saranurak, "Pattern-Avoiding Access in Binary Search Trees", FOCS (2015), arXiv:1507.06953.
- Benjamin Aram Berendsohn, László Kozma, Michal Opler, "Optimization with Pattern-Avoiding Input", STOC (2024), arXiv:2310.04236.
