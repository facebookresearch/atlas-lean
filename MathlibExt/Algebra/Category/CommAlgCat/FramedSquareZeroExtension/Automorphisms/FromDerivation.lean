/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PushoutUniversal
public import Mathlib.RingTheory.Derivation.ToSquareZero

/-!
# Derivations acting on framed square-zero extensions

A ground-ring derivation from the base algebra to the coefficient module defines
a framed endomorphism by adding the framed derivative of the projection. The
canonical action on the kernel gives a derivation into the actual kernel, and
Mathlib's square-zero lift constructs the algebra map. Its algebra tower is the
identity on the extending algebra, so the construction needs no section.

Composition adds derivations, and negation gives the inverse framed morphism.
The base ring retains its independent universe, and the ground-ring action on
the coefficients is the native restricted action from `ModuleCat.Algebra`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M : ModuleCat.{u} ↥S}

/-- The framing inclusion is injective. -/
theorem framingInclusion_injective (e : FramedSquareZeroExtension S M) :
    Function.Injective e.framingInclusion := by
  intro m n h
  apply e.kerIso.symm.injective
  exact Subtype.ext h

/-- Scaling a framed kernel element by a projection is multiplication by the
original lift, whether or not the extension has an algebra section. -/
theorem framingInclusion_smul_proj (e : FramedSquareZeroExtension S M)
    (x : ↥e.E) (m : M.carrier) :
    e.framingInclusion (e.proj.hom x • m) = x * e.framingInclusion m := by
  letI := e.kerMod
  change (e.kerIso.symm (e.proj.hom x • m)).val =
    x * (e.kerIso.symm m).val
  rw [e.kerIso.symm.map_smul]
  exact e.smul_eq_lift_mul (e.proj.hom x) (e.kerIso.symm m) x rfl

namespace Hom

/-- Pull a base derivation back to the extending algebra and express its values
in the actual kernel, with the native extending-algebra action on that ideal. -/
def derivationToKernel (e : FramedSquareZeroExtension S M)
    (d : Derivation k ↥S M.carrier) : Derivation k ↥e.E ↥e.ker := by
  let f : ↥e.E →ₗ[k] ↥e.E :=
    e.framingInclusion.comp (d.toLinearMap.comp e.proj.hom.toLinearMap)
  refine
    { toLinearMap := f.codRestrict (e.ker.restrictScalars k)
        (fun x => (e.kerIso.symm (d (e.proj.hom x))).property)
      map_one_eq_zero' := ?_
      leibniz' := ?_ }
  · apply Subtype.ext
    change e.framingInclusion (d (e.proj.hom 1)) = 0
    rw [map_one, d.map_one_eq_zero, map_zero]
  · intro x y
    apply Subtype.ext
    change e.framingInclusion (d (e.proj.hom (x * y))) =
      x * e.framingInclusion (d (e.proj.hom y)) +
        y * e.framingInclusion (d (e.proj.hom x))
    rw [map_mul, d.leibniz, map_add,
      e.framingInclusion_smul_proj, e.framingInclusion_smul_proj]

/-- The native kernel-valued derivation has the specified framed value. -/
@[simp]
theorem derivationToKernel_apply (e : FramedSquareZeroExtension S M)
    (d : Derivation k ↥S M.carrier) (x : ↥e.E) :
    (derivationToKernel e d x : ↥e.E) =
      e.framingInclusion (d (e.proj.hom x)) := rfl

/-- Mathlib's square-zero lift over the identity algebra tower of the extending
algebra gives the framed action of a base derivation. -/
def ofDerivation (e : FramedSquareZeroExtension S M)
    (d : Derivation k ↥S M.carrier) : e ⟶ e := by
  let f : ↥e.E →ₐ[k] ↥e.E :=
    liftOfDerivationToSquareZero e.ker
      (by simpa only [pow_two] using e.sqZero) (derivationToKernel e d)
  have hf (x : ↥e.E) : f x = x + e.framingInclusion (d (e.proj.hom x)) := by
    change e.framingInclusion (d (e.proj.hom x)) + x =
      x + e.framingInclusion (d (e.proj.hom x))
    exact add_comm _ _
  refine
    { hom := CommAlgCat.ofHom f
      comm := ?_
      frame := ?_ }
  · apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    change e.proj.hom (f x) = e.proj.hom x
    rw [hf, map_add, proj_framingInclusion, add_zero]
  · intro x hx
    have hx0 : e.proj.hom x.val = 0 :=
      RingHom.mem_ker.mp (e.ker_eq ▸ x.property)
    have hvalue : f x.val = x.val := by
      rw [hf, hx0, map_zero, map_zero, add_zero]
    change e.kerIso ⟨f x.val, hx⟩ = e.kerIso x
    exact congrArg e.kerIso (Subtype.ext hvalue)

/-- Literal evaluation of the framed endomorphism associated to a derivation. -/
@[simp]
theorem ofDerivation_apply (e : FramedSquareZeroExtension S M)
    (d : Derivation k ↥S M.carrier) (x : ↥e.E) :
    (ofDerivation e d).hom.hom x =
      x + e.framingInclusion (d (e.proj.hom x)) := by
  change e.framingInclusion (d (e.proj.hom x)) + x =
    x + e.framingInclusion (d (e.proj.hom x))
  exact add_comm _ _

/-- The derivation endomorphism preserves the projection. -/
@[simp]
theorem ofDerivation_proj (e : FramedSquareZeroExtension S M)
    (d : Derivation k ↥S M.carrier) (x : ↥e.E) :
    e.proj.hom ((ofDerivation e d).hom.hom x) = e.proj.hom x :=
  (ofDerivation e d).map_proj x

/-- The derivation endomorphism fixes every element of the actual kernel. -/
@[simp]
theorem ofDerivation_apply_ker (e : FramedSquareZeroExtension S M)
    (d : Derivation k ↥S M.carrier) (x : ↥e.ker) :
    (ofDerivation e d).hom.hom x.val = x.val := by
  rw [ofDerivation_apply]
  have hx0 : e.proj.hom x.val = 0 :=
    RingHom.mem_ker.mp (e.ker_eq ▸ x.property)
  rw [hx0, map_zero, map_zero, add_zero]

/-- The derivation endomorphism preserves the prescribed kernel framing. -/
theorem ofDerivation_frame (e : FramedSquareZeroExtension S M)
    (d : Derivation k ↥S M.carrier) (x : ↥e.ker)
    (hx : (ofDerivation e d).hom.hom x.val ∈ e.ker) :
    e.kerIso ⟨(ofDerivation e d).hom.hom x.val, hx⟩ = e.kerIso x :=
  (ofDerivation e d).frame x hx

/-- The derivation endomorphism fixes the inclusion of every coefficient. -/
@[simp]
theorem ofDerivation_framingInclusion (e : FramedSquareZeroExtension S M)
    (d : Derivation k ↥S M.carrier) (m : M.carrier) :
    (ofDerivation e d).hom.hom (e.framingInclusion m) =
      e.framingInclusion m := by
  rw [ofDerivation_apply, proj_framingInclusion, map_zero, map_zero, add_zero]

/-- The zero derivation defines the identity framed morphism. -/
@[simp]
theorem ofDerivation_zero (e : FramedSquareZeroExtension S M) :
    ofDerivation e (0 : Derivation k ↥S M.carrier) = 𝟙 e := by
  apply Hom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  change (ofDerivation e (0 : Derivation k ↥S M.carrier)).hom.hom x = x
  rw [ofDerivation_apply]
  simp

/-- Adding derivations corresponds to composing their actual framed morphisms. -/
theorem ofDerivation_comp (e : FramedSquareZeroExtension S M)
    (d₁ d₂ : Derivation k ↥S M.carrier) :
    ofDerivation e (d₁ + d₂) = ofDerivation e d₁ ≫ ofDerivation e d₂ := by
  apply Hom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  change (ofDerivation e (d₁ + d₂)).hom.hom x =
    (ofDerivation e d₂).hom.hom ((ofDerivation e d₁).hom.hom x)
  rw [ofDerivation_apply e (d₁ + d₂), ofDerivation_apply e d₂,
    ofDerivation_proj e d₁, ofDerivation_apply e d₁]
  change x + e.framingInclusion (d₁ (e.proj.hom x) + d₂ (e.proj.hom x)) =
    (x + e.framingInclusion (d₁ (e.proj.hom x))) +
      e.framingInclusion (d₂ (e.proj.hom x))
  rw [map_add, add_assoc]

/-- A derivation morphism followed by the negative derivation is the identity. -/
@[simp]
theorem ofDerivation_comp_neg (e : FramedSquareZeroExtension S M)
    (d : Derivation k ↥S M.carrier) :
    ofDerivation e d ≫ ofDerivation e (-d) = 𝟙 e := by
  rw [← ofDerivation_comp, add_neg_cancel, ofDerivation_zero]

/-- The negative derivation morphism followed by the original is the identity. -/
@[simp]
theorem ofDerivation_neg_comp (e : FramedSquareZeroExtension S M)
    (d : Derivation k ↥S M.carrier) :
    ofDerivation e (-d) ≫ ofDerivation e d = 𝟙 e := by
  rw [← ofDerivation_comp, neg_add_cancel, ofDerivation_zero]

/-- The existing framed inverse is the morphism of the negative derivation. -/
@[simp]
theorem ofDerivation_inv (e : FramedSquareZeroExtension S M)
    (d : Derivation k ↥S M.carrier) :
    (ofDerivation e d).inv = ofDerivation e (-d) := by
  have hInv : CategoryTheory.inv (ofDerivation e d : e ⟶ e) = ofDerivation e (-d) :=
    IsIso.inv_eq_of_hom_inv_id (C := FramedSquareZeroExtension S M)
      (f := (ofDerivation e d : e ⟶ e)) (g := (ofDerivation e (-d) : e ⟶ e))
      (ofDerivation_comp_neg e d)
  change @Groupoid.inv (FramedSquareZeroExtension S M) _ e e
    (ofDerivation e d) = ofDerivation e (-d)
  exact (Groupoid.inv_eq_inv (C := FramedSquareZeroExtension S M)
    (ofDerivation e d : e ⟶ e)).trans hInv

/-- Distinct derivations give distinct actual framed morphisms. -/
theorem ofDerivation_injective (e : FramedSquareZeroExtension S M) :
    Function.Injective (ofDerivation e) := by
  intro d₁ d₂ h
  apply Derivation.ext
  intro s
  obtain ⟨x, rfl⟩ := e.proj_surj s
  apply e.framingInclusion_injective
  have hvalue := congrArg (fun f : e ⟶ e => f.hom.hom x) h
  rw [ofDerivation_apply, ofDerivation_apply] at hvalue
  exact add_left_cancel hvalue

end Hom

end CommAlgCat.FramedSquareZeroExtension
