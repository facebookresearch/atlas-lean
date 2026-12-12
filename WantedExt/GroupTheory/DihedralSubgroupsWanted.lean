/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.DihedralPresentations
public import Mathlib.GroupTheory.QuotientGroup.Basic

namespace DihedralGroup

public theorem square_half_turn_normal :
    (Subgroup.zpowers ((r 1 : DihedralGroup 4) ^ 2)).Normal := by
  have h : Subgroup.center (DihedralGroup 4) =
      Subgroup.zpowers ((r 1 : DihedralGroup 4) ^ 2) := by
    simpa only [r_one_pow] using
      (center_eq_closure_of_even_ne_two (n := 4) (by decide) (by decide))
  rw [← h]
  infer_instance

/-- For the square's symmetry group, take the quarter-turn `r = DihedralGroup.r 1` and
reflection `s = DihedralGroup.sr 0`. The half-turn subgroup `N = ⟨r²⟩` is normal.
The proper nonidentity subgroups are exactly `⟨r⟩`, `⟨r², s⟩`, `⟨r², rs⟩`, `N`,
and `⟨rⁱs⟩` for `0 ≤ i < 4`. The first three contain `N`; the reflection subgroup
lies in `⟨r², s⟩` for even `i` and in `⟨r², rs⟩` for odd `i`. Their first three
quotient images are `⟨rN⟩`, `⟨sN⟩`, and `⟨rsN⟩`, which are exactly the proper
nonidentity subgroups of the quotient. Both classifications are biconditionals.
Here `rⁱs` means `r ^ i * s`, respecting the rotation–reflection convention.

See J. S. Milne, *Group Theory*, version 4.01 (2025), Chapter 1, Example 1.49,
p. 23, including both subgroup diagrams. -/
theorem_wanted square_subgroups :
    let r : DihedralGroup 4 := DihedralGroup.r 1
    let s : DihedralGroup 4 := DihedralGroup.sr 0
    let N := Subgroup.zpowers (r ^ 2)
    let R := Subgroup.zpowers r
    let E := Subgroup.closure ({r ^ 2, s} : Set (DihedralGroup 4))
    let O := Subgroup.closure ({r ^ 2, r * s} : Set (DihedralGroup 4))
    let F := fun i : Fin 4 => Subgroup.zpowers (r ^ i.val * s)
    letI : N.Normal := square_half_turn_normal
    let q := QuotientGroup.mk' N
    N.Normal ∧
    (∀ H : Subgroup (DihedralGroup 4),
      (H ≠ ⊥ ∧ H ≠ ⊤) ↔
        H = R ∨ H = E ∨ H = O ∨ H = N ∨ ∃ i : Fin 4, H = F i) ∧
    (N ≤ R ∧ N ≤ E ∧ N ≤ O) ∧
    (∀ i : Fin 4, (Even i.val → F i ≤ E) ∧ (Odd i.val → F i ≤ O)) ∧
    (R.map q = Subgroup.zpowers (q r) ∧
      E.map q = Subgroup.zpowers (q s) ∧
      O.map q = Subgroup.zpowers (q (r * s))) ∧
    (∀ K : Subgroup ((DihedralGroup 4) ⧸ N),
      (K ≠ ⊥ ∧ K ≠ ⊤) ↔
        K = Subgroup.zpowers (q r) ∨ K = Subgroup.zpowers (q s) ∨
          K = Subgroup.zpowers (q (r * s)))

end DihedralGroup
