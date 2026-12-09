# The conjugates of a subgroup correspond to the cosets of its normalizer

Let $H$ be a subgroup of a group $G$. The map $gN_G(H) \mapsto gHg^{-1}$ is a well-defined bijection from the left cosets of the [normalizer](normalizer.md) $N_G(H)$ onto the set of subgroups conjugate to $H$. (In the notation $A^x = x^{-1}Ax$ of [conjugate subgroups](../../subgroup-embedding/polynormal-and-paranormal-subgroups/conj-subgroup.md), $gHg^{-1} = H^{g^{-1}}$, so these are the conjugates $H^x$, $x \in G$.) In particular, when the set of left cosets of $N_G(H)$ in $G$ is finite, $H$ has exactly $[G : N_G(H)]$ distinct [conjugates](../../subgroup-embedding/polynormal-and-paranormal-subgroups/conj-subgroup.md), and this number divides $|G|$ when $G$ is finite.

This is the [orbit–coset bijection](../../permutation-groups/group-actions/orbit-in-bijection-with-cosets-of-stabilizer.md) for the action of $G$ on its subgroups by conjugation, in which the orbit of $H$ is its set of conjugates and its stabilizer is $N_G(H)$.

## Expansion

Statement prerequisites:

- [Normalizer of a subset of a group](normalizer.md)
- [Conjugate subgroup](../../subgroup-embedding/polynormal-and-paranormal-subgroups/conj-subgroup.md)
- [Index of a subgroup](../../group-basics/cosets-index-and-normality/subgroup-index.md)

Proof prerequisites:

- [An orbit is in bijection with the cosets of the stabilizer](../../permutation-groups/group-actions/orbit-in-bijection-with-cosets-of-stabilizer.md)
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../group-basics/lagrange-theorem.md)

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, Corollary 4.8 and Example 4.6; for the divisibility, Chapter 1, Theorem 1.26 (Lagrange), $(G : 1) = (G : H)(H : 1)$ for finite $G$, applied to $N_G(H)$.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the fact that a subgroup's index divides the order of the group, applied to $N_G(H)$: [`Subgroup.index_dvd_card`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Index.lean#L373 "Subgroup.index_dvd_card"), in `Mathlib.GroupTheory.Index`.
