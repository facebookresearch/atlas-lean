/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Schreier

/-!
# Schur's theorem on finite central quotients

If the center of a group has finite index, the commutator subgroup is finite. A commutator
`⁅g, h⁆` depends only on the cosets of `g` and `h` modulo the center, so there are finitely many
commutators, and then the commutator subgroup is finite
(`Subgroup.instFiniteSubtypeMemCommutatorOfElemCommutatorSet`).

Source: Manoj K. Yadav, *Central Quotient Versus Commutator Subgroup of Groups*, §1.
-/

namespace MetaMathlibExt

open scoped commutatorElement

/-- Multiplying the first entry of a commutator by a central element does not change it. -/
private theorem commutatorElement_mul_center_left {G : Type*} [Group G] {z : G}
    (hz : z ∈ Subgroup.center G) (g k : G) : ⁅g * z, k⁆ = ⁅g, k⁆ := by
  have hzk : z * k = k * z := (Subgroup.mem_center_iff.mp hz k).symm
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev,
    show g * z * k * (z⁻¹ * g⁻¹) * k⁻¹ = g * (z * k * z⁻¹) * g⁻¹ * k⁻¹ by group, hzk,
    mul_inv_cancel_right]

/-- A commutator depends only on the cosets of its entries modulo the center. -/
private theorem commutatorElement_mul_center {G : Type*} [Group G] {z w : G}
    (hz : z ∈ Subgroup.center G) (hw : w ∈ Subgroup.center G) (g h : G) :
    ⁅g * z, h * w⁆ = ⁅g, h⁆ := by
  rw [commutatorElement_mul_center_left hz, ← commutatorElement_inv,
    commutatorElement_mul_center_left hw, commutatorElement_inv]

@[expose] public section

/-- **Schur's theorem on finite central quotients.** Let $G$ be a group whose center $Z(G)$ has
finite index. Then the commutator subgroup $G'$ is finite.

Source: Manoj K. Yadav, *Central Quotient Versus Commutator Subgroup of Groups*, §1, first
paragraph, p. 1. -/
public theorem finite_commutator_of_finiteIndex_center {G : Type*} [Group G]
    (h : (Subgroup.center G).FiniteIndex) : Finite (commutator G) := by
  have : Finite (G ⧸ Subgroup.center G) := Subgroup.finite_quotient_of_finiteIndex
  let f : (G ⧸ Subgroup.center G) × (G ⧸ Subgroup.center G) → G := fun p => ⁅p.1.out, p.2.out⁆
  have hsub : commutatorSet G ⊆ Set.range f := by
    rintro _ ⟨g, k, rfl⟩
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center G) g
    obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center G) k
    refine ⟨((g : G ⧸ Subgroup.center G), (k : G ⧸ Subgroup.center G)), ?_⟩
    change ⁅(g : G ⧸ Subgroup.center G).out, (k : G ⧸ Subgroup.center G).out⁆ = ⁅g, k⁆
    rw [hz, hw, commutatorElement_mul_center z.2 w.2]
  have : Finite (commutatorSet G) := (Set.finite_range f).subset hsub
  infer_instance

end

end MetaMathlibExt
