/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupAction.CommutingAbelianAction

/-!
# Tests for `MathlibExt.GroupTheory.GroupAction.CommutingAbelianAction`
-/

set_option autoImplicit false

@[expose] public section

#check @MulAction.range_toPermHom_le_range_toPermHom
#check @MulAction.existsUnique_smul_eq_smul
#check @MulAction.commutingHom
#check @MulAction.commutingHom_smul
#check @MulAction.ker_commutingHom
#check @MulAction.commutingHom_injective
#check @MulAction.commutingHom_surjective
#check @MulAction.commutingMulEquiv
#check @MulAction.toPermHom_comp_commutingHom
#check @GeneralizedDihedralGroup.invAction
#check @GeneralizedDihedralGroup
#check @Equiv.Perm.mul_mul_inv_eq_inv
#check @Equiv.Perm.mul_sq_eq_one
#check @Equiv.Perm.mem_sup_zpowers_iff
#check @Equiv.Perm.normal_subgroupOf_sup_zpowers
#check @Equiv.Perm.index_subgroupOf_sup_zpowers
#check @Equiv.Perm.exists_mulEquiv_generalizedDihedralGroup
#check @MulAction.commutingHom_properties
#check @Equiv.Perm.sup_zpowers_properties

/-- The regular action of `ℤ/3ℤ` on itself commutes with itself, so `g ↦ c_g` is injective. -/
example : Function.Injective
    (MulAction.commutingHom (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3))
      (Multiplicative (ZMod 3))) :=
  MulAction.commutingHom_injective

/-- For the regular action of `ℤ/3ℤ` on itself, `g` acts as `g`. -/
example (g : Multiplicative (ZMod 3)) :
    MulAction.commutingHom (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3))
      (Multiplicative (ZMod 3)) g = g := by
  have h := MulAction.commutingHom_smul (C := Multiplicative (ZMod 3))
    (S := Multiplicative (ZMod 3)) g 1
  simpa [smul_eq_mul] using h

/-- Inversion on `ℤ/3ℤ` inverts its regular action, so conjugating a translation by it gives the
inverse translation. -/
example {g : Equiv.Perm (Multiplicative (ZMod 3))}
    (hg : g ∈ (MulAction.toPermHom (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3))).range) :
    Equiv.inv _ * g * (Equiv.inv _)⁻¹ = g⁻¹ :=
  Equiv.Perm.mul_mul_inv_eq_inv le_rfl (fun c s => by simp [mul_comm]) hg

/-- In `Dih(ℤ/3ℤ)`, the generator `t` of `ℤ/2ℤ` conjugates the generator `a` of `ℤ/3ℤ` to `a⁻¹`;
as `a ≠ a⁻¹`, this distinguishes the semidirect product from the direct product. -/
example :
    let a : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
    let t : GeneralizedDihedralGroup (Multiplicative (ZMod 3)) :=
      SemidirectProduct.inr (Multiplicative.ofAdd 1)
    t * SemidirectProduct.inl a * t⁻¹ = SemidirectProduct.inl a⁻¹ ∧ a ≠ a⁻¹ := by
  decide

/-- For the regular action of `ℤ/3ℤ` on itself, `g ↦ c_g` is bijective (step (a), item 4). -/
example : Function.Bijective
    (MulAction.commutingHom (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3))
      (Multiplicative (ZMod 3))) :=
  (MulAction.commutingHom_properties _ _ _).2.2.2 inferInstance inferInstance

/-- Inversion on `ℤ/3ℤ` inverts the regular action (step (b), item 1). -/
example {g : Equiv.Perm (Multiplicative (ZMod 3))}
    (hg : g ∈ (MulAction.toPermHom (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3))).range) :
    Equiv.inv _ * g * (Equiv.inv _)⁻¹ = g⁻¹ :=
  (Equiv.Perm.sup_zpowers_properties le_rfl (fun c s => by simp [mul_comm])
    (by ext x; simp [sq])).1 g hg
