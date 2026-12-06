/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.LieRinehartAlgebra.H1Pullback

/-!
# Transport of first Lie–Rinehart cohomology

Over a fixed base ring `R`, an equivalence over `σ : A₁ ≃ₐ[R] A₂` transports the
kernel of the degree-one coboundary and the image of the degree-zero coboundary inside it.
The resulting equivalence of the existing `H¹` modules is `R`-linear, even when the
coefficient algebras differ. On representatives it applies `σ` to the value and the inverse
Lie equivalence to the input. No action of the coefficient algebras on cohomology is assumed.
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

local notation "S₁" => lowDegreeShortComplex R (A := A₁) (L := L₁)
local notation "S₂" => lowDegreeShortComplex R (A := A₂) (L := L₂)

/-- A closed one-cochain remains closed under forward transport. -/
lemma oneCochainLinearEquiv_closed (α : OneCochain A₁ L₁) (h : d₁₂ R α = 0) :
    d₁₂ R (E.oneCochainLinearEquiv α) = 0 := by
  rw [E.d₁₂_natural, h, map_zero]

/-- A closed one-cochain remains closed under inverse transport. -/
lemma oneCochainLinearEquiv_symm_closed (β : OneCochain A₂ L₂) (h : d₁₂ R β = 0) :
    d₁₂ R (E.oneCochainLinearEquiv.symm β) = 0 := by
  rw [E.d₁₂_natural_symm, h, map_zero]

private def cyclesEquiv : LinearMap.ker (S₁).g.hom ≃ₗ[R] LinearMap.ker (S₂).g.hom where
  toFun z := ⟨E.oneCochainLinearEquiv z.val,
    LinearMap.mem_ker.mpr (E.oneCochainLinearEquiv_closed _ (LinearMap.mem_ker.mp z.property))⟩
  invFun z := ⟨E.oneCochainLinearEquiv.symm z.val,
    LinearMap.mem_ker.mpr
      (E.oneCochainLinearEquiv_symm_closed _ (LinearMap.mem_ker.mp z.property))⟩
  left_inv z := Subtype.ext (E.oneCochainLinearEquiv.symm_apply_apply z.val)
  right_inv z := Subtype.ext (E.oneCochainLinearEquiv.apply_symm_apply z.val)
  map_add' x y := Subtype.ext (E.oneCochainLinearEquiv.map_add x.val y.val)
  map_smul' r x := Subtype.ext (E.oneCochainLinearEquiv.map_smul r x.val)

private lemma map_boundaries :
    (S₁).moduleCatToCycles.range.map E.cyclesEquiv.toLinearMap = (S₂).moduleCatToCycles.range := by
  ext z
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    refine ⟨ULift.up (σ a.down), Subtype.ext ?_⟩
    exact E.d₀₁_natural a.down
  · rintro ⟨b, rfl⟩
    refine ⟨(S₁).moduleCatToCycles (ULift.up (σ.symm b.down)), ⟨_, rfl⟩, Subtype.ext ?_⟩
    have h := (E.d₀₁_natural (σ.symm b.down)).symm
    rw [AlgEquiv.apply_symm_apply] at h
    exact h

private def quotientEquiv : (S₁).moduleCatLeftHomologyData.H ≃ₗ[R]
    (S₂).moduleCatLeftHomologyData.H :=
  Submodule.Quotient.equiv _ _ E.cyclesEquiv E.map_boundaries

/-- The `R`-linear equivalence on the actual first cohomology modules induced by
`α ↦ σ ∘ α ∘ E⁻¹`. It descends the equivalence of cycles through the images of `d₀₁`. -/
def h1LinearEquiv : lowDegreeH1 R (A := A₁) (L := L₁) ≃ₗ[R]
    lowDegreeH1 R (A := A₂) (L := L₂) :=
  (S₁).moduleCatHomologyIso.toLinearEquiv.trans
    (E.quotientEquiv.trans (S₂).moduleCatHomologyIso.toLinearEquiv.symm)

/-- Forward transport of a class has representative `σ ∘ α ∘ E⁻¹`. -/
lemma h1LinearEquiv_h1Class (α : OneCochain A₁ L₁) (h : d₁₂ R α = 0) :
    E.h1LinearEquiv (h1Class α h) =
      h1Class (E.oneCochainLinearEquiv α) (E.oneCochainLinearEquiv_closed α h) := by
  apply (ModuleCat.mono_iff_injective (S₂).moduleCatHomologyIso.hom).1 inferInstance
  change (S₂).moduleCatHomologyIso.hom ((S₂).moduleCatHomologyIso.inv
    (E.quotientEquiv ((S₁).moduleCatHomologyIso.hom (h1Class α h)))) = _
  rw [Iso.inv_hom_id_apply, moduleCatHomologyIso_h1Class, moduleCatHomologyIso_h1Class]
  rfl

/-- Inverse transport of a class has representative `σ⁻¹ ∘ β ∘ E`. -/
lemma h1LinearEquiv_symm_h1Class (β : OneCochain A₂ L₂) (h : d₁₂ R β = 0) :
    E.h1LinearEquiv.symm (h1Class β h) =
      h1Class (E.oneCochainLinearEquiv.symm β) (E.oneCochainLinearEquiv_symm_closed β h) := by
  apply E.h1LinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply, E.h1LinearEquiv_h1Class]
  congr 1
  exact (E.oneCochainLinearEquiv.apply_symm_apply β).symm

end LieRinehartAlgebra.Equiv

namespace LieRinehartAlgebra.Equiv

universe v

variable {R A : Type*} {L M : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [Module A L] [LieRingModule L A] [LieAlgebra R L]
  [LieRinehartRing A L] [LieRinehartAlgebra R A L]
  [LieRing M] [Module A M] [LieRingModule M A] [LieAlgebra R M]
  [LieRinehartRing A M] [LieRinehartAlgebra R A M]

/-- Over the identity of the coefficient algebra, inverse transport on all of `H¹` is
exactly the contravariant pullback on `H¹` along the forward Lie–Rinehart morphism. -/
lemma h1LinearEquiv_symm_eq_pullbackH1
    (E : LieRinehartAlgebra.Equiv (AlgEquiv.refl : A ≃ₐ[R] A) L M) :
    ModuleCat.ofHom E.h1LinearEquiv.symm.toLinearMap =
      (show Hom (AlgHom.id R A) L M from E.toHom).pullbackH1 := by
  let S := lowDegreeShortComplex R (A := A) (L := M)
  have surj := (ModuleCat.epi_iff_surjective S.homologyπ).1 inferInstance
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  obtain ⟨z, rfl⟩ := surj c
  let α : OneCochain A M := S.iCycles z
  have hz : d₁₂ R α = 0 :=
    congrArg (fun f : S.cycles ⟶ S.X₃ ↦ f z) S.iCycles_g
  have hcycle : ofClosed α hz = z := by
    apply (ModuleCat.mono_iff_injective S.iCycles).1 inferInstance
    exact iCycles_ofClosed α hz
  have hclass : S.homologyπ z = h1Class α hz := by
    rw [h1Class, hcycle]
  change E.h1LinearEquiv.symm (S.homologyπ z) =
    (show Hom (AlgHom.id R A) L M from E.toHom).pullbackH1 (S.homologyπ z)
  rw [hclass, E.h1LinearEquiv_symm_h1Class]
  exact (Hom.pullbackH1_equiv_h1Class E α hz (E.oneCochainLinearEquiv_symm_closed α hz)).symm

end LieRinehartAlgebra.Equiv
