/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.HomTorsorComposition

/-!
# Derivation torsors of relative framed extension maps

Relative maps over a fixed coefficient linear map are equivalent to actual
framed maps from its coefficient pushout. This existing universal equivalence
transfers native derivation coordinates to relative maps, including coefficient
maps with a kernel or proper image.

The native action is actual postcomposition with a target derivation
automorphism. Its vector difference evaluates to the framing of the literal
difference of the two images. No inverse relative map, flatness, or algebra
section is required.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension.RelativeHom

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M N : ModuleCat.{u} ↥S} {φ : M.carrier →ₗ[↥S] N.carrier}
  {e₁ : FramedSquareZeroExtension S M} {e₂ e₃ : FramedSquareZeroExtension S N}

/-- Derivations translate relative maps by actual target postcomposition. -/
instance derivationVAdd : VAdd (Derivation k ↥S N.carrier) (RelativeHom φ e₁ e₂) where
  vadd d r := r.comp (ofHom (Hom.ofDerivation e₂ d))

/-- Relative vector differences use the genuine coefficient-pushout universal equivalence. -/
instance derivationVSub : VSub (Derivation k ↥S N.carrier) (RelativeHom φ e₁ e₂) where
  vsub f g := (e₁.pushoutDesc φ f -ᵥ e₁.pushoutDesc φ g : Derivation k ↥S N.carrier)

/-- The action retains actual relative composition with the target automorphism. -/
theorem derivation_vadd_eq (d : Derivation k ↥S N.carrier) (r : RelativeHom φ e₁ e₂) :
    d +ᵥ r = r.comp (ofHom (Hom.ofDerivation e₂ d)) := rfl

/-- The relative difference is the native difference of the two actual universal factors. -/
theorem derivation_vsub_eq (f g : RelativeHom φ e₁ e₂) :
    (f -ᵥ g : Derivation k ↥S N.carrier) =
      e₁.pushoutDesc φ f -ᵥ e₁.pushoutDesc φ g := rfl

/-- Translation adds the target framing of the derivation to each literal image. -/
@[simp]
theorem derivation_vadd_apply (d : Derivation k ↥S N.carrier)
    (r : RelativeHom φ e₁ e₂) (x : ↥e₁.E) :
    (d +ᵥ r).hom.hom x =
      r.hom.hom x + e₂.framingInclusion (d (e₁.proj.hom x)) := by
  change (Hom.ofDerivation e₂ d).hom.hom (r.hom.hom x) = _
  rw [Hom.ofDerivation_apply, r.map_proj]

/-- The universal framed factor commutes with actual target postcomposition. -/
theorem pushoutDesc_postcomp (r : RelativeHom φ e₁ e₂) (h : e₂ ⟶ e₃) :
    e₁.pushoutDesc φ (r.comp (ofHom h)) = e₁.pushoutDesc φ r ≫ h := by
  symm
  apply e₁.pushoutDesc_unique φ (r.comp (ofHom h))
  change (e₁.pushoutRelativeHom φ).hom ≫ ((e₁.pushoutDesc φ r).hom ≫ h.hom) =
    r.hom ≫ h.hom
  rw [← Category.assoc, e₁.pushoutDesc_comp_hom φ r]

/-- Universal factorization preserves the exact derivation translation. -/
@[simp]
theorem pushoutDesc_derivation_vadd (d : Derivation k ↥S N.carrier)
    (r : RelativeHom φ e₁ e₂) :
    e₁.pushoutDesc φ (d +ᵥ r) = d +ᵥ e₁.pushoutDesc φ r :=
  pushoutDesc_postcomp r (Hom.ofDerivation e₂ d)

/-- Restriction of a translated universal factor is the translated relative map. -/
@[simp]
theorem pushoutHomEquiv_derivation_vadd (d : Derivation k ↥S N.carrier)
    (h : e₁.pushout φ ⟶ e₂) :
    e₁.pushoutHomEquiv φ e₂ (d +ᵥ h) = d +ᵥ e₁.pushoutHomEquiv φ e₂ h := by
  apply RelativeHom.ext
  change (e₁.pushoutRelativeHom φ).hom ≫
      (h.hom ≫ (Hom.ofDerivation e₂ d).hom) =
    ((e₁.pushoutRelativeHom φ).hom ≫ h.hom) ≫ (Hom.ofDerivation e₂ d).hom
  exact (Category.assoc _ _ _).symm

/-- Images of any two relative maps over the same coefficient map differ in the actual kernel. -/
theorem image_difference_mem (f g : RelativeHom φ e₁ e₂) (x : ↥e₁.E) :
    f.hom.hom x - g.hom.hom x ∈ e₂.ker := by
  rw [e₂.ker_eq, RingHom.mem_ker]
  change e₂.proj.hom (f.hom.hom x - g.hom.hom x) = 0
  rw [map_sub, f.map_proj, g.map_proj, sub_self]

/-- Relative derivation differences retain the actual image difference on every lift. -/
@[simp]
theorem derivation_vsub_apply_proj (f g : RelativeHom φ e₁ e₂) (x : ↥e₁.E) :
    (f -ᵥ g : Derivation k ↥S N.carrier) (e₁.proj.hom x) =
      e₂.kerIso ⟨f.hom.hom x - g.hom.hom x, image_difference_mem f g x⟩ := by
  have hf : (e₁.pushoutDesc φ f).hom.hom ((e₁.pushoutRelativeHom φ).hom.hom x) =
      f.hom.hom x :=
    congrArg (fun q : e₁.E ⟶ e₂.E => q.hom x) (e₁.pushoutDesc_comp_hom φ f)
  have hg : (e₁.pushoutDesc φ g).hom.hom ((e₁.pushoutRelativeHom φ).hom.hom x) =
      g.hom.hom x :=
    congrArg (fun q : e₁.E ⟶ e₂.E => q.hom x) (e₁.pushoutDesc_comp_hom φ g)
  calc
    (f -ᵥ g : Derivation k ↥S N.carrier) (e₁.proj.hom x) =
        (e₁.pushoutDesc φ f -ᵥ e₁.pushoutDesc φ g : Derivation k ↥S N.carrier)
          ((e₁.pushout φ).proj.hom ((e₁.pushoutRelativeHom φ).hom.hom x)) :=
      congrArg (f -ᵥ g : Derivation k ↥S N.carrier)
        ((e₁.pushoutRelativeHom φ).map_proj x).symm
    _ = e₂.kerIso ⟨f.hom.hom x - g.hom.hom x, image_difference_mem f g x⟩ := by
      rw [Hom.derivation_vsub_apply_proj]
      apply congrArg e₂.kerIso
      apply Subtype.ext
      change (e₁.pushoutDesc φ f).hom.hom ((e₁.pushoutRelativeHom φ).hom.hom x) -
        (e₁.pushoutDesc φ g).hom.hom ((e₁.pushoutRelativeHom φ).hom.hom x) =
          f.hom.hom x - g.hom.hom x
      rw [hf, hg]

/-- A genuine source lift computes the relative derivation difference. -/
theorem derivation_vsub_apply_lift (f g : RelativeHom φ e₁ e₂)
    (s : ↥S) (x : ↥e₁.E) (hx : e₁.proj.hom x = s) :
    (f -ᵥ g : Derivation k ↥S N.carrier) s =
      e₂.kerIso ⟨f.hom.hom x - g.hom.hom x, image_difference_mem f g x⟩ := by
  rw [← hx]
  exact derivation_vsub_apply_proj f g x

/-- Including the relative derivation difference recovers the two literal images. -/
theorem framingInclusion_derivation_vsub (f g : RelativeHom φ e₁ e₂) (x : ↥e₁.E) :
    e₂.framingInclusion ((f -ᵥ g : Derivation k ↥S N.carrier) (e₁.proj.hom x)) =
      f.hom.hom x - g.hom.hom x := by
  rw [derivation_vsub_apply_proj, framingInclusion_apply, e₂.kerIso.symm_apply_apply]

/-- Translating the reference by its actual relative difference recovers the relative map. -/
@[simp]
theorem derivation_vsub_vadd (f g : RelativeHom φ e₁ e₂) :
    (f -ᵥ g : Derivation k ↥S N.carrier) +ᵥ g = f := by
  apply (e₁.pushoutHomEquiv φ e₂).symm.injective
  change e₁.pushoutDesc φ ((f -ᵥ g : Derivation k ↥S N.carrier) +ᵥ g) =
    e₁.pushoutDesc φ f
  rw [pushoutDesc_derivation_vadd]
  exact Hom.derivation_vsub_vadd (e₁.pushoutDesc φ f) (e₁.pushoutDesc φ g)

/-- Subtracting the relative reference after translation recovers the native derivation. -/
@[simp]
theorem derivation_vadd_vsub (d : Derivation k ↥S N.carrier)
    (g : RelativeHom φ e₁ e₂) : (d +ᵥ g) -ᵥ g = d := by
  change (e₁.pushoutDesc φ (d +ᵥ g) -ᵥ e₁.pushoutDesc φ g : Derivation k ↥S N.carrier) = d
  rw [pushoutDesc_derivation_vadd]
  exact Hom.derivation_vadd_vsub d (e₁.pushoutDesc φ g)

/-- Actual relative translations form the native additive derivation action. -/
instance derivationAddAction :
    AddAction (Derivation k ↥S N.carrier) (RelativeHom φ e₁ e₂) where
  vadd d r := r.comp (ofHom (Hom.ofDerivation e₂ d))
  zero_vadd r := by
    apply (e₁.pushoutHomEquiv φ e₂).symm.injective
    change e₁.pushoutDesc φ ((0 : Derivation k ↥S N.carrier) +ᵥ r) = e₁.pushoutDesc φ r
    rw [pushoutDesc_derivation_vadd, zero_vadd]
  add_vadd d₁ d₂ r := by
    apply (e₁.pushoutHomEquiv φ e₂).symm.injective
    change e₁.pushoutDesc φ ((d₁ + d₂) +ᵥ r) = e₁.pushoutDesc φ (d₁ +ᵥ (d₂ +ᵥ r))
    rw [pushoutDesc_derivation_vadd, pushoutDesc_derivation_vadd,
      pushoutDesc_derivation_vadd, add_vadd]

/-- A nonempty actual relative-map space is a native torsor under target-valued derivations. -/
instance derivationAddTorsor [Nonempty (RelativeHom φ e₁ e₂)] :
    AddTorsor (Derivation k ↥S N.carrier) (RelativeHom φ e₁ e₂) where
  toAddAction := inferInstance
  vsub f g := (e₁.pushoutDesc φ f -ᵥ e₁.pushoutDesc φ g : Derivation k ↥S N.carrier)
  nonempty := inferInstance
  vsub_vadd' := derivation_vsub_vadd
  vadd_vsub' := derivation_vadd_vsub

/-- Any supplied relative map gives genuine native derivation coordinates. -/
def derivationEquivOf (g : RelativeHom φ e₁ e₂) :
    RelativeHom φ e₁ e₂ ≃ Derivation k ↥S N.carrier := by
  letI : Nonempty (RelativeHom φ e₁ e₂) := ⟨g⟩
  exact (Equiv.vaddConst g).symm

/-- Relative coordinates retain the actual vector difference. -/
@[simp]
theorem derivationEquivOf_apply (g f : RelativeHom φ e₁ e₂) :
    derivationEquivOf g f = (f -ᵥ g : Derivation k ↥S N.carrier) := rfl

/-- Relative coordinate reconstruction translates its actual reference map. -/
@[simp]
theorem derivationEquivOf_symm_apply (g : RelativeHom φ e₁ e₂)
    (d : Derivation k ↥S N.carrier) :
    (derivationEquivOf g).symm d = d +ᵥ g := rfl

/-- The universal equivalence identifies the actual relative and framed coordinates. -/
theorem derivationEquivOf_pushoutDesc (g f : RelativeHom φ e₁ e₂) :
    derivationEquivOf g f =
      Hom.derivationEquivOf (e₁.pushoutDesc φ g) (e₁.pushoutDesc φ f) := rfl

/-- There is a unique target-valued derivation relating any two actual relative maps. -/
theorem existsUnique_derivation_vadd (f g : RelativeHom φ e₁ e₂) :
    ∃! d : Derivation k ↥S N.carrier, d +ᵥ g = f := by
  refine ⟨f -ᵥ g, derivation_vsub_vadd f g, ?_⟩
  intro d hd
  have h := congrArg (fun q : RelativeHom φ e₁ e₂ =>
    (q -ᵥ g : Derivation k ↥S N.carrier)) hd
  rw [derivation_vadd_vsub] at h
  exact h

/-- Relative maps exist exactly when the actual coefficient pushout is equivalent to the target. -/
theorem nonempty_iff_equiv_pushout :
    Nonempty (RelativeHom φ e₁ e₂) ↔ (e₁.pushout φ).Equiv e₂ := by
  constructor
  · rintro ⟨r⟩
    exact (e₁.pushoutDesc φ r).equiv
  · intro h
    obtain ⟨g⟩ := Hom.nonempty_iff_equiv.mpr h
    exact ⟨e₁.pushoutHomEquiv φ e₂ g⟩

section AffineCoordinates

variable [Nonempty (RelativeHom φ e₁ e₂)]

/-- A genuine relative reference gives native residue-algebra affine coordinates. -/
def derivationAffineEquivOf (g : RelativeHom φ e₁ e₂) :
    RelativeHom φ e₁ e₂ ≃ᵃ[↥S] Derivation k ↥S N.carrier :=
  (AffineEquiv.vaddConst ↥S g).symm

/-- Relative affine coordinates retain the actual vector difference. -/
@[simp]
theorem derivationAffineEquivOf_apply (g f : RelativeHom φ e₁ e₂) :
    derivationAffineEquivOf g f = (f -ᵥ g : Derivation k ↥S N.carrier) := rfl

/-- Relative affine reconstruction retains the actual translated reference. -/
@[simp]
theorem derivationAffineEquivOf_symm_apply (g : RelativeHom φ e₁ e₂)
    (d : Derivation k ↥S N.carrier) :
    (derivationAffineEquivOf g).symm d = d +ᵥ g := rfl

/-- Its native linear part is the identity on the target derivation module. -/
@[simp]
theorem derivationAffineEquivOf_linear (g : RelativeHom φ e₁ e₂) :
    (derivationAffineEquivOf g).linear = LinearEquiv.refl ↥S (Derivation k ↥S N.carrier) := rfl

end AffineCoordinates

end CommAlgCat.FramedSquareZeroExtension.RelativeHom
