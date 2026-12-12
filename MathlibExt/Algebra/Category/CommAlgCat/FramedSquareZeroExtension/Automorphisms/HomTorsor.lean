/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.Equivalence
public import Mathlib.Algebra.Torsor.Basic

/-!
# Derivation torsors of actual framed extension maps

For two framed square-zero extensions with the same base and coefficient
module, derivations act on their actual maps by postcomposition with the
corresponding target automorphism. The difference of two maps is the native
derivation of their composite with the inverse reference map. Its value on a
base element is the framing of the actual difference of the two images of a
lift.

A nonempty map space is a native additive torsor. Supplying an actual reference
map gives coordinates without assuming that arbitrary extensions are
equivalent. All constructions retain the independent ground-ring universe.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension.Hom

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M : ModuleCat.{u} ↥S} {e₁ e₂ : FramedSquareZeroExtension S M}

/-- A framed map carries each coefficient inclusion to the target inclusion. -/
theorem map_framingInclusion (h : e₁ ⟶ e₂) (m : M.carrier) :
    h.hom.hom (e₁.framingInclusion m) = e₂.framingInclusion m :=
  (RelativeHom.ofHom h).map_kerIso_symm m

/-- The native derivation action is actual postcomposition in the target. -/
instance derivationVAdd : VAdd (Derivation k ↥S M.carrier) (e₁ ⟶ e₂) where
  vadd d h := h ≫ ofDerivation e₂ d

/-- The native vector difference is the derivation of the relative composite. -/
instance derivationVSub : VSub (Derivation k ↥S M.carrier) (e₁ ⟶ e₂) where
  vsub f g := (CategoryTheory.inv g ≫ f).toDerivation

/-- The derivation action retains its actual categorical composition. -/
theorem derivation_vadd_eq (d : Derivation k ↥S M.carrier) (h : e₁ ⟶ e₂) :
    d +ᵥ h = h ≫ ofDerivation e₂ d := rfl

/-- The vector difference retains its actual relative composite. -/
theorem derivation_vsub_eq (f g : e₁ ⟶ e₂) :
    (f -ᵥ g : Derivation k ↥S M.carrier) = (CategoryTheory.inv g ≫ f).toDerivation := rfl

/-- A derivation adds its target framing to the image of every source element. -/
@[simp]
theorem derivation_vadd_apply (d : Derivation k ↥S M.carrier)
    (h : e₁ ⟶ e₂) (x : ↥e₁.E) :
    (d +ᵥ h).hom.hom x =
      h.hom.hom x + e₂.framingInclusion (d (e₁.proj.hom x)) := by
  change (ofDerivation e₂ d).hom.hom (h.hom.hom x) = _
  rw [ofDerivation_apply, h.map_proj]

/-- The two images of a source element differ in the actual target kernel. -/
theorem image_difference_mem (f g : e₁ ⟶ e₂) (x : ↥e₁.E) :
    f.hom.hom x - g.hom.hom x ∈ e₂.ker := by
  rw [e₂.ker_eq, RingHom.mem_ker]
  change e₂.proj.hom (f.hom.hom x - g.hom.hom x) = 0
  rw [map_sub, f.map_proj, g.map_proj, sub_self]

/-- A vector difference is evaluated by the two literal images of any lift. -/
@[simp]
theorem derivation_vsub_apply_proj (f g : e₁ ⟶ e₂) (x : ↥e₁.E) :
    (f -ᵥ g : Derivation k ↥S M.carrier) (e₁.proj.hom x) =
      e₂.kerIso ⟨f.hom.hom x - g.hom.hom x, image_difference_mem f g x⟩ := by
  have hg : (CategoryTheory.inv g).hom.hom (g.hom.hom x) = x :=
    congrArg (fun q : e₁ ⟶ e₁ => q.hom.hom x) (IsIso.hom_inv_id g)
  calc
    (f -ᵥ g : Derivation k ↥S M.carrier) (e₁.proj.hom x) =
        (CategoryTheory.inv g ≫ f).toDerivation (e₂.proj.hom (g.hom.hom x)) := by
      exact congrArg (CategoryTheory.inv g ≫ f).toDerivation (g.map_proj x).symm
    _ = e₂.kerIso ⟨f.hom.hom x - g.hom.hom x, image_difference_mem f g x⟩ := by
      rw [toDerivation_apply_proj]
      apply congrArg e₂.kerIso
      apply Subtype.ext
      change f.hom.hom ((CategoryTheory.inv g).hom.hom (g.hom.hom x)) - g.hom.hom x =
        f.hom.hom x - g.hom.hom x
      rw [hg]

/-- Any source lift computes the same native vector difference. -/
theorem derivation_vsub_apply_lift (f g : e₁ ⟶ e₂) (s : ↥S) (x : ↥e₁.E)
    (hx : e₁.proj.hom x = s) :
    (f -ᵥ g : Derivation k ↥S M.carrier) s =
      e₂.kerIso ⟨f.hom.hom x - g.hom.hom x, image_difference_mem f g x⟩ := by
  rw [← hx]
  exact derivation_vsub_apply_proj f g x

/-- Including the vector difference recovers the actual difference of images. -/
theorem framingInclusion_derivation_vsub (f g : e₁ ⟶ e₂) (x : ↥e₁.E) :
    e₂.framingInclusion ((f -ᵥ g : Derivation k ↥S M.carrier) (e₁.proj.hom x)) =
      f.hom.hom x - g.hom.hom x := by
  rw [derivation_vsub_apply_proj, framingInclusion_apply, e₂.kerIso.symm_apply_apply]

/-- Adding the actual vector difference to its reference map recovers the map. -/
@[simp]
theorem derivation_vsub_vadd (f g : e₁ ⟶ e₂) :
    (f -ᵥ g : Derivation k ↥S M.carrier) +ᵥ g = f := by
  change g ≫ ofDerivation e₂ (CategoryTheory.inv g ≫ f).toDerivation = f
  rw [ofDerivation_toDerivation, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

/-- Subtracting the reference after a derivation translation recovers the derivation. -/
@[simp]
theorem derivation_vadd_vsub (d : Derivation k ↥S M.carrier) (g : e₁ ⟶ e₂) :
    (d +ᵥ g) -ᵥ g = d := by
  change (CategoryTheory.inv g ≫ (g ≫ ofDerivation e₂ d)).toDerivation = d
  rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp, toDerivation_ofDerivation]

/-- The actual vector difference of a framed map from itself is zero. -/
@[simp]
theorem derivation_vsub_self (g : e₁ ⟶ e₂) :
    (g -ᵥ g : Derivation k ↥S M.carrier) = 0 := by
  change (CategoryTheory.inv g ≫ g).toDerivation = 0
  rw [IsIso.inv_hom_id, toDerivation_id]

/-- The actual derivation translations form a native additive action. -/
instance derivationAddAction : AddAction (Derivation k ↥S M.carrier) (e₁ ⟶ e₂) where
  vadd d h := h ≫ ofDerivation e₂ d
  zero_vadd h := by
    change h ≫ ofDerivation e₂ 0 = h
    rw [ofDerivation_zero, Category.comp_id]
  add_vadd d₁ d₂ h := by
    change h ≫ ofDerivation e₂ (d₁ + d₂) =
      (h ≫ ofDerivation e₂ d₂) ≫ ofDerivation e₂ d₁
    rw [add_comm d₁ d₂, ofDerivation_comp, Category.assoc]

/-- Any nonempty actual framed-map space is a native derivation torsor. -/
instance derivationAddTorsor [Nonempty (e₁ ⟶ e₂)] :
    AddTorsor (Derivation k ↥S M.carrier) (e₁ ⟶ e₂) where
  toAddAction := inferInstance
  vsub f g := (CategoryTheory.inv g ≫ f).toDerivation
  nonempty := inferInstance
  vsub_vadd' := derivation_vsub_vadd
  vadd_vsub' := derivation_vadd_vsub

/-- A genuine reference map gives native derivation coordinates on its map space. -/
def derivationEquivOf (g : e₁ ⟶ e₂) :
    (e₁ ⟶ e₂) ≃ Derivation k ↥S M.carrier := by
  letI : Nonempty (e₁ ⟶ e₂) := ⟨g⟩
  exact (Equiv.vaddConst g).symm

/-- Coordinates are the actual vector difference from the reference map. -/
@[simp]
theorem derivationEquivOf_apply (g f : e₁ ⟶ e₂) :
    derivationEquivOf g f = (f -ᵥ g : Derivation k ↥S M.carrier) := rfl

/-- Inverse coordinates translate the actual reference map. -/
@[simp]
theorem derivationEquivOf_symm_apply (g : e₁ ⟶ e₂)
    (d : Derivation k ↥S M.carrier) :
    (derivationEquivOf g).symm d = d +ᵥ g := rfl

/-- The chosen reference has zero derivation coordinate. -/
@[simp]
theorem derivationEquivOf_self (g : e₁ ⟶ e₂) : derivationEquivOf g g = 0 := by
  change (CategoryTheory.inv g ≫ g).toDerivation = 0
  rw [IsIso.inv_hom_id, toDerivation_id]

/-- There is a unique derivation translating one actual framed map to another. -/
theorem existsUnique_derivation_vadd (f g : e₁ ⟶ e₂) :
    ∃! d : Derivation k ↥S M.carrier, d +ᵥ g = f := by
  refine ⟨f -ᵥ g, derivation_vsub_vadd f g, ?_⟩
  intro d hd
  have h := congrArg (fun q : e₁ ⟶ e₂ =>
    (q -ᵥ g : Derivation k ↥S M.carrier)) hd
  rw [derivation_vadd_vsub] at h
  exact h

/-- The vector difference determines the literal image relative to its reference. -/
theorem map_eq_add_derivation_vsub (f g : e₁ ⟶ e₂) (x : ↥e₁.E) :
    f.hom.hom x = g.hom.hom x +
      e₂.framingInclusion ((f -ᵥ g : Derivation k ↥S M.carrier) (e₁.proj.hom x)) := by
  have h := congrArg (fun q : e₁ ⟶ e₂ => q.hom.hom x) (derivation_vsub_vadd f g)
  rw [derivation_vadd_apply] at h
  exact h.symm

/-- Coordinates relative to the identity agree with the existing endomorphism API. -/
@[simp]
theorem derivationEquivOf_id (e : FramedSquareZeroExtension S M) (h : e ⟶ e) :
    derivationEquivOf (𝟙 e) h = h.toDerivation := by
  change (CategoryTheory.inv (𝟙 e : e ⟶ e) ≫ h).toDerivation = h.toDerivation
  rw [IsIso.inv_id, Category.id_comp]

end CommAlgCat.FramedSquareZeroExtension.Hom
