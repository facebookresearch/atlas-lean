# Direct product of two groups

Let $G$ and $H$ be groups. The *direct product* $G \times H$ is the set of pairs $(g, h)$ with $g \in G$ and $h \in H$, with componentwise operations: $(g, h)(g', h') = (gg', hh')$, identity $(1, 1)$ and $(g, h)^{-1} = (g^{-1}, h^{-1})$. It is a group.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 1, 1.5.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Prod.instGroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Prod.lean#L135 "Prod.instGroup"), in `Mathlib.Algebra.Group.Prod`.
