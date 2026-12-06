/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.LieRinehartAlgebra.CochainTransport
public import MathlibExt.Algebra.LieRinehartAlgebra.LowDegreeSecondCohomology

/-!
# Transport of second Lie–Rinehart cohomology

Over a fixed base ring `R`, a compatible equivalence over `σ : A₁ ≃ₐ[R] A₂`
transports closed two-cochains by applying the inverse Lie equivalence in both
slots and `σ` to the value. This equivalence carries the image of `d₁₂` onto
the image of `d₁₂` and thus induces an `R`-linear equivalence on second cohomology.
-/

public section

noncomputable section

open CategoryTheory LieRinehartCohomology

namespace LieRinehartAlgebra.Equiv

variable {R A₁ A₂ L₁ L₂ : Type*} [CommRing R] [CommRing A₁] [CommRing A₂]
  [Algebra R A₁] [Algebra R A₂]
  [LieRing L₁] [Module A₁ L₁] [LieRingModule L₁ A₁] [LieAlgebra R L₁]
  [LieRing L₂] [Module A₂ L₂] [LieRingModule L₂ A₂] [LieAlgebra R L₂]
  [LieRinehartRing A₁ L₁] [LieRinehartAlgebra R A₁ L₁]
  [LieRinehartRing A₂ L₂] [LieRinehartAlgebra R A₂ L₂]
  {σ : A₁ ≃ₐ[R] A₂} (E : LieRinehartAlgebra.Equiv σ L₁ L₂)

local notation "S₁" => secondCochainShortComplex R (A := A₁) (L := L₁)
local notation "S₂" => secondCochainShortComplex R (A := A₂) (L := L₂)

/-- On a triple, the coboundary of the transported form applies the inverse Lie
 equivalence to each argument of the original coboundary, then `σ` to its value. -/
lemma d₂₃_twoCochainLinearEquiv_apply (ω : TwoCochain A₁ L₁) (x y z : L₂) :
    d₂₃ R (E.twoCochainLinearEquiv ω) ![x, y, z] =
      σ (d₂₃ R ω ![E.inverse x, E.inverse y, E.inverse z]) := by
  have bracket (u v : L₂) : E.inverse ⁅u, v⁆ = ⁅E.inverse u, E.inverse v⁆ :=
    E.inverse.toLieEquiv.map_lie u v
  simp only [d₂₃_apply, twoCochainLinearEquiv_apply, map_sub, map_add, E.map_anchor,
    apply_inverse_apply, bracket]

/-- The forward transport of a closed two-cochain is closed. -/
lemma twoCochainLinearEquiv_closed (ω : TwoCochain A₁ L₁) (hω : d₂₃ R ω = 0) :
    d₂₃ R (E.twoCochainLinearEquiv ω) = 0 := by
  apply threeCochain_ext
  intro x y z
  rw [E.d₂₃_twoCochainLinearEquiv_apply, hω, zero_apply, map_zero]
  rfl

/-- The inverse transport of a closed two-cochain is closed. -/
lemma twoCochainLinearEquiv_symm_closed (η : TwoCochain A₂ L₂) (hη : d₂₃ R η = 0) :
    d₂₃ R (E.twoCochainLinearEquiv.symm η) = 0 := by
  have h : E.inverse.twoCochainLinearEquiv η = E.twoCochainLinearEquiv.symm η := by
    apply twoCochain_ext
    intro x y
    rw [twoCochainLinearEquiv_apply, twoCochainLinearEquiv_symm_apply,
      inverse_inverse_apply, inverse_inverse_apply]
  rw [← h]
  exact E.inverse.twoCochainLinearEquiv_closed η hη

private def cyclesEquiv : LinearMap.ker (S₁).g.hom ≃ₗ[R] LinearMap.ker (S₂).g.hom where
  toFun z := ⟨E.twoCochainLinearEquiv z.val,
    LinearMap.mem_ker.mpr (E.twoCochainLinearEquiv_closed _ (LinearMap.mem_ker.mp z.property))⟩
  invFun z := ⟨E.twoCochainLinearEquiv.symm z.val,
    LinearMap.mem_ker.mpr
      (E.twoCochainLinearEquiv_symm_closed _ (LinearMap.mem_ker.mp z.property))⟩
  left_inv z := Subtype.ext (E.twoCochainLinearEquiv.symm_apply_apply z.val)
  right_inv z := Subtype.ext (E.twoCochainLinearEquiv.apply_symm_apply z.val)
  map_add' x y := Subtype.ext (E.twoCochainLinearEquiv.map_add x.val y.val)
  map_smul' r x := Subtype.ext (E.twoCochainLinearEquiv.map_smul r x.val)

private lemma map_boundaries :
    (S₁).moduleCatToCycles.range.map E.cyclesEquiv.toLinearMap = (S₂).moduleCatToCycles.range := by
  ext z
  constructor
  · rintro ⟨_, ⟨α, rfl⟩, rfl⟩
    exact ⟨E.oneCochainLinearEquiv α, Subtype.ext (E.d₁₂_natural α)⟩
  · rintro ⟨β, rfl⟩
    refine ⟨(S₁).moduleCatToCycles (E.oneCochainLinearEquiv.symm β), ⟨_, rfl⟩, Subtype.ext ?_⟩
    exact (E.d₁₂_natural (E.oneCochainLinearEquiv.symm β)).symm.trans
      (congrArg (d₁₂ R) (E.oneCochainLinearEquiv.apply_symm_apply
        (show OneCochain A₂ L₂ from β)))

private def quotientEquiv : (S₁).moduleCatLeftHomologyData.H ≃ₗ[R]
    (S₂).moduleCatLeftHomologyData.H :=
  Submodule.Quotient.equiv _ _ E.cyclesEquiv E.map_boundaries

/-- The `R`-linear equivalence of the native second cohomology modules, obtained by
transporting closed two-forms modulo the image of the degree-one coboundary. -/
def h2LinearEquiv : lowDegreeH2 R (A := A₁) (L := L₁) ≃ₗ[R]
    lowDegreeH2 R (A := A₂) (L := L₂) :=
  (S₁).moduleCatHomologyIso.toLinearEquiv.trans
    (E.quotientEquiv.trans (S₂).moduleCatHomologyIso.toLinearEquiv.symm)

/-- Forward transport takes the class of `ω` to the class represented by the
form `(y,z) ↦ σ (ω ![E.inverse y, E.inverse z])`. -/
lemma h2LinearEquiv_h2Class (ω : TwoCochain A₁ L₁) (hω : d₂₃ R ω = 0) :
    E.h2LinearEquiv (h2Class ω hω) =
      h2Class (E.twoCochainLinearEquiv ω) (E.twoCochainLinearEquiv_closed ω hω) := by
  apply (ModuleCat.mono_iff_injective (S₂).moduleCatHomologyIso.hom).1 inferInstance
  change (S₂).moduleCatHomologyIso.hom ((S₂).moduleCatHomologyIso.inv
    (E.quotientEquiv ((S₁).moduleCatHomologyIso.hom (h2Class ω hω)))) = _
  rw [Iso.inv_hom_id_apply, moduleCatHomologyIso_h2Class, moduleCatHomologyIso_h2Class]
  rfl

/-- Inverse transport takes the class of `η` to the class represented by the
form `(x,y) ↦ σ.symm (η ![E x, E y])`. -/
lemma h2LinearEquiv_symm_h2Class (η : TwoCochain A₂ L₂) (hη : d₂₃ R η = 0) :
    E.h2LinearEquiv.symm (h2Class η hη) =
      h2Class (E.twoCochainLinearEquiv.symm η) (E.twoCochainLinearEquiv_symm_closed η hη) := by
  apply E.h2LinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply, E.h2LinearEquiv_h2Class]
  congr 1
  exact (E.twoCochainLinearEquiv.apply_symm_apply η).symm

end LieRinehartAlgebra.Equiv
