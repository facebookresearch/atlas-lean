/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.GroundRestriction.Derivations
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.HomTorsor

/-!
# Ground restriction of actual framed-map torsors

Original framed maps restrict through the faithful algebra functor. Native
derivation translation and actual vector differences commute with this
restriction. An actual reference map gives coordinates in the structural
precomposition kernel, and the exact lift condition is vanishing on the
original larger-ground image. No existence of an arbitrary reference is assumed.
-/

@[expose] public noncomputable section

universe uR uk u

open CategoryTheory
open scoped ModuleCat.Algebra CommAlgCat.FramedGroundScalars

namespace CommAlgCat.FramedSquareZeroExtension.Hom

variable {R : Type uR} {k : Type uk} [CommRing R] [CommRing k] [Algebra R k]
  {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
  {e₁ e₂ : FramedSquareZeroExtension S M}
local notation "groundMap" => algebraMap R k

/-- The actual original derivation translation commutes with ground restriction. -/
@[simp]
theorem restrictGround_derivation_vadd (d : Derivation k ↥S M.carrier) (h : e₁ ⟶ e₂) :
    (d +ᵥ h).restrictGround groundMap =
      restrictGroundDerivation (R := R) d +ᵥ h.restrictGround groundMap := by
  change (h.comp (ofDerivation e₂ d)).restrictGround groundMap =
    (h.restrictGround groundMap).comp
      (ofDerivation (e₂.restrictGround groundMap) (restrictGroundDerivation (R := R) d))
  rw [restrictGround_comp, restrictGround_ofDerivation]

/-- The actual vector difference retains every original value under ground restriction. -/
@[simp]
theorem restrictGround_derivation_vsub (h g : e₁ ⟶ e₂) :
    (h.restrictGround groundMap -ᵥ g.restrictGround groundMap :
        Derivation R ↥((CommAlgCat.restrictScalars groundMap).obj S) M.carrier) =
      restrictGroundDerivation (R := R) (h -ᵥ g : Derivation k ↥S M.carrier) := by
  apply Derivation.ext
  intro s
  change (h.restrictGround groundMap -ᵥ g.restrictGround groundMap :
    Derivation R ↥((CommAlgCat.restrictScalars groundMap).obj S) M.carrier) s =
      (h -ᵥ g : Derivation k ↥S M.carrier) s
  obtain ⟨x, hx⟩ := e₁.proj_surj s
  rw [← hx, derivation_vsub_apply_proj, derivation_vsub_apply_proj] <;> rfl

/-- Original reference coordinates commute with native ground restriction. -/
@[simp]
theorem derivationEquivOf_restrictGround (g h : e₁ ⟶ e₂) :
    derivationEquivOf (g.restrictGround groundMap) (h.restrictGround groundMap) =
      restrictGroundDerivation (R := R) (derivationEquivOf g h) :=
  restrictGround_derivation_vsub h g

/-- An actual original reference gives coordinates in the native larger-ground kernel. -/
def groundKernelEquivOf (g : e₁ ⟶ e₂) :
    (e₁ ⟶ e₂) ≃ groundDerivationKernel (R := R) (S := S) (M := M) :=
  (derivationEquivOf g).trans (restrictGroundDerivationEquiv (R := R)).toEquiv

/-- The actual kernel coordinates are those of the actual restricted reference. -/
@[simp]
theorem groundKernelEquivOf_apply (g h : e₁ ⟶ e₂) :
    (groundKernelEquivOf (R := R) g h).val =
      derivationEquivOf (g.restrictGround groundMap) (h.restrictGround groundMap) :=
  (derivationEquivOf_restrictGround (R := R) g h).symm

/-- Inverse kernel coordinates translate the original supplied reference. -/
@[simp]
theorem groundKernelEquivOf_symm_apply (g : e₁ ⟶ e₂)
    (d : groundDerivationKernel (R := R) (S := S) (M := M)) :
    (groundKernelEquivOf (R := R) g).symm d =
      ascendGroundDerivation (R := R) d.val ((mem_groundDerivationKernel d.val).mp d.property) +ᵥ g := rfl

/-- A map over the restricted ground lifts precisely when its actual
reference difference annihilates the original larger-ground image. -/
theorem exists_restrictGround_eq_iff_of_reference (g : e₁ ⟶ e₂)
    (h : e₁.restrictGround groundMap ⟶ e₂.restrictGround groundMap) :
    (∃ j : e₁ ⟶ e₂, j.restrictGround groundMap = h) ↔
      ∀ c : k, derivationEquivOf (g.restrictGround groundMap) h (algebraMap k ↥S c) = 0 := by
  constructor
  · rintro ⟨j, rfl⟩
    intro c
    rw [derivationEquivOf_restrictGround]
    exact (derivationEquivOf g j).map_algebraMap c
  · intro hh
    let d := derivationEquivOf (g.restrictGround groundMap) h
    let e := ascendGroundDerivation (R := R) d hh
    refine ⟨e +ᵥ g, ?_⟩
    rw [restrictGround_derivation_vadd, restrictGroundDerivation_ascendGroundDerivation]
    exact derivation_vsub_vadd h (g.restrictGround groundMap)

/-- Original ground restriction keeps the unique vector translating two actual maps. -/
theorem restrictGround_unique_translation (g h : e₁ ⟶ e₂) :
    restrictGroundDerivation (R := R) (derivationEquivOf g h) +ᵥ g.restrictGround groundMap =
      h.restrictGround groundMap := by
  rw [← restrictGround_derivation_vadd, derivation_vsub_vadd]

/-- The supplied reference has the zero native larger-ground kernel coordinate. -/
@[simp]
theorem groundKernelEquivOf_self (g : e₁ ⟶ e₂) : groundKernelEquivOf (R := R) g g = 0 := by
  apply Subtype.ext
  change restrictGroundDerivation (R := R) (derivationEquivOf g g) = 0
  rw [derivationEquivOf_self, map_zero]

end CommAlgCat.FramedSquareZeroExtension.Hom
