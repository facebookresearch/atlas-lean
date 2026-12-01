# The kernel of a homomorphism from a group is a normal subgroup

Let $G$ be a group, let $M$ be a set with a multiplication and an identity element $1$ satisfying $1x = x1 = x$, and let $\varphi \colon G \to M$ be a map with $\varphi(1) = 1$ and $\varphi(xy) = \varphi(x)\varphi(y)$ for all $x, y \in G$ (for example a homomorphism of groups). Then the [kernel](../group-homomorphism-kernel.md) $\ker\varphi = \{g \in G : \varphi(g) = 1\}$ is a [normal subgroup](../normal-subgroup.md) of $G$: $gkg^{-1} \in \ker\varphi$ for all $g \in G$ and $k \in \ker\varphi$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 1, Proposition 1.41 (for homomorphisms of groups; the more general codomain follows the Mathlib declaration below).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`MonoidHom.normal_ker`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subgroup/Ker.lean#L368 "MonoidHom.normal_ker"), in `Mathlib.Algebra.Group.Subgroup.Ker`.
