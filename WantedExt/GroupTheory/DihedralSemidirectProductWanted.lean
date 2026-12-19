/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

@[expose] public section

open scoped Pointwise

namespace DihedralGroup

/-- **The dihedral group is a semidirect product of its rotations and a reflection.**
For a natural number $n \ge 2$, let $D_n = \operatorname{DihedralGroup}(n)$,
$r = r_1$ and $s = s_0$ (Mathlib's `sr 0`). Then $|D_n| = 2n$, $r$ has order $n$,
$s$ has order $2$, and $srs^{-1} = r^{-1}$. The cyclic subgroup $R = \langle r \rangle$
is normal, the setwise product $RS$ with $S = \langle s \rangle$ is all of $D_n$,
and $R \cap S = \{1\}$. There is an action $\theta : S \to \operatorname{Aut}(R)$
with $\theta(s)(r^i) = r^{-i}$ for every integer $i$, and the map $(x,y) \mapsto xy$
is a group isomorphism $R \rtimes_\theta S \to D_n$.

Sources: J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf),
version 4.01 (2025), Example 3.9(a), Definition 3.8 and the preceding construction,
p. 46, and Example 1.17, pp. 13–14; K. Conrad,
[*Semidirect products*](https://kconrad.math.uconn.edu/blurbs/grouptheory/semidirect-product.pdf),
Example 3.10, p. 6. -/
theorem_wanted exists_mulEquiv_rotations_reflection (n : ℕ) (_hn : 2 ≤ n) :
    let D := DihedralGroup n
    let r : D := DihedralGroup.r 1
    let s : D := DihedralGroup.sr 0
    let R := Subgroup.zpowers r
    let S := Subgroup.zpowers s
    Nat.card D = 2 * n ∧
      orderOf r = n ∧
      orderOf s = 2 ∧
      s * r * s⁻¹ = r⁻¹ ∧
      R.Normal ∧
      (R : Set D) * (S : Set D) = Set.univ ∧
      R ⊓ S = ⊥ ∧
      ∃ θ : S →* MulAut R,
        (∀ i : ℤ,
          θ ⟨s, Subgroup.mem_zpowers s⟩ ⟨r ^ i, Subgroup.zpow_mem_zpowers r i⟩ =
            ⟨r ^ (-i), Subgroup.zpow_mem_zpowers r (-i)⟩) ∧
        ∃ e : (R ⋊[θ] S) ≃* D,
          ∀ (x : R) (y : S), e ⟨x, y⟩ = (x : D) * (y : D)

end DihedralGroup
