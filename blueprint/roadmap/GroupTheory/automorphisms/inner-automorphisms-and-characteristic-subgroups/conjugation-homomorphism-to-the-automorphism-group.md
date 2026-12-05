# Conjugation homomorphism from a group to its automorphism group

Let $G$ be a group. For $g \in G$ the map $i_g\colon G \to G$, $i_g(h) = g h g^{-1}$, is an automorphism of $G$, and $g \mapsto i_g$ is a group homomorphism $G \to \operatorname{Aut}(G)$: $i_{gg'} = i_g \circ i_{g'}$. The automorphisms of the form $i_g$ are the *inner automorphisms* of $G$; they form the image $\operatorname{Inn}(G)$ of this homomorphism.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 3, "Automorphisms of groups", p. 43.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`MulAut.conj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/End.lean#L721 "MulAut.conj").
