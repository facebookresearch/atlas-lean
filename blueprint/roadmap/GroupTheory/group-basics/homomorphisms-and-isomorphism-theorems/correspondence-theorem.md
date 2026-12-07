# Correspondence theorem for groups

Let $N$ be a [normal subgroup](../normal-subgroup.md) of a group $G$ and let $\pi \colon G \to G/N$ be the quotient map. Then $\bar H \mapsto \pi^{-1}(\bar H)$ is a bijection from the set of subgroups of $G/N$ onto the set of subgroups of $G$ that contain $N$, with inverse $H \mapsto \pi(H) = H/N$, and it preserves and reflects inclusion: $\bar H_1 \subseteq \bar H_2$ if and only if $\pi^{-1}(\bar H_1) \subseteq \pi^{-1}(\bar H_2)$. In other words, it is an isomorphism of partially ordered sets.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 1, Theorem 1.47 and Corollary 1.48.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`QuotientGroup.comapMk'OrderIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/QuotientGroup/Basic.lean#L381 "QuotientGroup.comapMk'OrderIso"), in `Mathlib.GroupTheory.QuotientGroup.Basic`.
