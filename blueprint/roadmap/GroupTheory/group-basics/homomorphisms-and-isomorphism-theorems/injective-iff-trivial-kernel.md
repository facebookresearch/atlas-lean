# A homomorphism from a group is injective if and only if its kernel is trivial

Let $G$ be a group, let $M$ be a set with a multiplication and a two-sided identity $1$, and let $\varphi \colon G \to M$ preserve products and the identity (for example a homomorphism of groups). Then $\varphi$ is injective if and only if its [kernel](../group-homomorphism-kernel.md) is the trivial subgroup $\{1\}$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 1, section "Kernels and quotients", p. 20 (for homomorphisms of groups; the more general codomain follows the Mathlib declaration below).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`MonoidHom.ker_eq_bot_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subgroup/Ker.lean#L323 "MonoidHom.ker_eq_bot_iff"), in `Mathlib.Algebra.Group.Subgroup.Ker`.
