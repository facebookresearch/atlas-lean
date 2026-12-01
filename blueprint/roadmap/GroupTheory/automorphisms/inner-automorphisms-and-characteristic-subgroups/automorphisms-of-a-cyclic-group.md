# The automorphism group of a cyclic group of order n is the unit group of Z/nZ

Let $G$ be a cyclic group and $n = |G|$, with the convention $n = 0$ when $G$ is infinite (so $\mathbb{Z}/0\mathbb{Z} = \mathbb{Z}$). Then the automorphism group $\operatorname{Aut}(G)$ is isomorphic to the group of units $(\mathbb{Z}/n\mathbb{Z})^\times$. Under the isomorphism of the declaration, the automorphism $x \mapsto x^m$ of $G$ corresponds to the class of $m$, and every automorphism of $G$ has this form for some $m$ prime to $n$. For an infinite cyclic group the only automorphisms are $x \mapsto x$ and $x \mapsto x^{-1}$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Summary 3.5(a), p. 45 (for finite $G$; the infinite case, $n = 0$, follows the Mathlib declaration below).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`IsCyclic.mulAutMulEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Cyclic.lean#L720 "IsCyclic.mulAutMulEquiv").
