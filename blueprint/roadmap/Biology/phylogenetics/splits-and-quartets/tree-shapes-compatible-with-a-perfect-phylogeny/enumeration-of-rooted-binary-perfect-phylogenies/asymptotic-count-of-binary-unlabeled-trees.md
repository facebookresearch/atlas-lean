# Asymptotic count of binary unlabeled trees

This page asks how fast the number of rooted binary unlabeled trees grows as the number of leaves grows. These trees are the rooted binary perfect phylogenies in which every leaf has value 1.

A *rooted binary unlabeled tree* is a rooted tree in which every internal node has exactly two children and the leaves carry no labels. Two trees are identified if they differ by swapping the two subtrees at a node. Let $u_s$ be the number of rooted binary unlabeled trees with $s$ leaves; the numbers $u_s$ form the *Wedderburn–Etherington* sequence $1, 1, 1, 2, 3, 6, 11, 23, \dots$. Here $\approx$ describes the asymptotic growth of $u_s$ as $s \to \infty$, with the constants shown to four decimal places.

**Theorem.** As $s \to \infty$, $u_s$ follows the Wedderburn–Etherington count $\approx 0.3188\,(2.4833)^s s^{-3/2}$ of rooted binary unlabeled trees with $s$ leaves.

## Sources

- Chloe E. Shiff and Noah A. Rosenberg, "Enumeration of rooted binary perfect phylogenies", Discrete Applied Mathematics 380 (2026), 538–561, <https://doi.org/10.1016/j.dam.2025.10.053>; numbering as in arXiv:2410.14915: Section 1 (Introduction).
