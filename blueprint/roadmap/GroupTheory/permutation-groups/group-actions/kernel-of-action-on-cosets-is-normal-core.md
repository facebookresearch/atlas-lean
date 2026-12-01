# The kernel of the action on cosets is the normal core

Let $H$ be a subgroup of a group $G$ and let $G$ act on the set $G/H$ of left cosets by $g \cdot xH = gxH$. The kernel of the corresponding [homomorphism $G \to \operatorname{Sym}(G/H)$](action-as-homomorphism-to-symmetric-group.md) is the [normal core](../../group-basics/cosets-index-and-normality/normal-core.md) of $H$, the largest normal subgroup of $G$ contained in $H$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, Proposition 4.9, Lemma 4.10 and section "Action on the left cosets".
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Subgroup.normalCore_eq_ker`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Quotient.lean#L428 "Subgroup.normalCore_eq_ker"), in `Mathlib.GroupTheory.GroupAction.Quotient`.
