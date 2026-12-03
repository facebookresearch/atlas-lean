# Characteristic subgroup

Let $G$ be a group. A subgroup $H$ of $G$ is *characteristic* if $\varphi^{-1}(H) = H$ for every automorphism $\varphi$ of $G$.

**Remark (not part of the linked definition).** Equivalently, $\varphi(H) = H$ for every automorphism $\varphi$, or $\varphi(H) \le H$ for every automorphism $\varphi$.

## Sources

- At the Mathlib revision below, the two equivalent forms are `Subgroup.characteristic_iff_map_eq` and `Subgroup.characteristic_iff_map_le` in `Mathlib.Algebra.Group.Subgroup.Basic`.
- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Definition 3.6 and the paragraph after it, p. 45.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Subgroup.Characteristic`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subgroup/Basic.lean#L238 "Subgroup.Characteristic").
