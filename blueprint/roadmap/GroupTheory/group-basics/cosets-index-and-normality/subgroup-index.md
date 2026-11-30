# Index of a subgroup

Let $H$ be a [subgroup](../subgroup.md) of a group $G$. The *index* $[G : H]$ of $H$ in $G$ is the number of left cosets $gH$ of $H$ in $G$, that is, the number of elements of $G/H$, when this number is finite, and $0$ by convention when there are infinitely many left cosets. For finite $G$, [Lagrange's theorem](../lagrange-theorem.md) gives $[G : H] = |G|/|H|$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 1, p. 17 (definition of the index $(G : H)$, which Milne allows to be infinite).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Subgroup.index`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Index.lean#L55 "Subgroup.index"), in `Mathlib.GroupTheory.Index`.
