/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.RestrictScalars
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Splitting

/-!
# Ground-ring restriction of actual framed square-zero extensions

A ground-ring map R → k restricts the extending and base commutative algebras
through the existing scalar-restriction functor. The projection, kernel ideal,
canonical base-module action and original linear framing are unchanged.
The original framed morphisms restrict with their actual maps and framing
squares retained. The resulting functor is faithful.
-/

@[expose] public noncomputable section

universe uR uk u

open CategoryTheory

namespace CommAlgCat.FramedSquareZeroExtension

variable {R : Type uR} {k : Type uk} [CommRing R] [CommRing k]
  {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}

/-- Restrict only the ground ring; retain the original projection, canonical
kernel action and original linear framing. -/
def restrictGround (f : R →+* k) (e : FramedSquareZeroExtension S M) :
    FramedSquareZeroExtension ((CommAlgCat.restrictScalars f).obj S) M where
  E := (CommAlgCat.restrictScalars f).obj e.E
  proj := (CommAlgCat.restrictScalars f).map e.proj
  ker := e.ker
  proj_surj := e.proj_surj
  ker_eq := e.ker_eq
  sqZero := e.sqZero
  kerMod := e.kerMod
  smul_eq_lift_mul := e.smul_eq_lift_mul
  kerIso := e.kerIso

/-- The extending algebra is the actual native restricted commutative algebra. -/
@[simp]
theorem restrictGround_E (f : R →+* k) (e : FramedSquareZeroExtension S M) :
    (e.restrictGround f).E = (CommAlgCat.restrictScalars f).obj e.E := rfl

/-- The restricted projection has the original ring function. -/
@[simp]
theorem restrictGround_proj_apply (f : R →+* k) (e : FramedSquareZeroExtension S M)
    (x : ↥e.E) : (e.restrictGround f).proj.hom x = e.proj.hom x := rfl

/-- The actual kernel ideal is unchanged. -/
@[simp]
theorem restrictGround_ker (f : R →+* k) (e : FramedSquareZeroExtension S M) :
    (e.restrictGround f).ker = e.ker := rfl

/-- The original linear kernel identification is retained. -/
@[simp]
theorem restrictGround_kerIso_apply (f : R →+* k) (e : FramedSquareZeroExtension S M)
    (x : e.ker) : (e.restrictGround f).kerIso x = e.kerIso x := rfl

/-- Ground restriction keeps each original framing element in the extending algebra. -/
@[simp]
theorem restrictGround_framingInclusion_apply (f : R →+* k)
    (e : FramedSquareZeroExtension S M) (m : M.carrier) :
    (e.restrictGround f).framingInclusion m = e.framingInclusion m := rfl

namespace Hom

variable {e₁ e₂ e₃ : FramedSquareZeroExtension S M}

/-- Restrict the original framed morphism through the actual algebra functor. -/
def restrictGround (f : R →+* k) (h : Hom e₁ e₂) :
    Hom (e₁.restrictGround f) (e₂.restrictGround f) where
  hom := (CommAlgCat.restrictScalars f).map h.hom
  comm := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    exact h.map_proj x
  frame := h.frame

/-- The restricted morphism retains the original algebra function. -/
@[simp]
theorem restrictGround_apply (f : R →+* k) (h : Hom e₁ e₂) (x : ↥e₁.E) :
    (h.restrictGround f).hom.hom x = h.hom.hom x := rfl

/-- The actual identity framed morphism is preserved. -/
@[simp]
theorem restrictGround_id (f : R →+* k) (e : FramedSquareZeroExtension S M) :
    (Hom.id e).restrictGround f = Hom.id (e.restrictGround f) := by
  apply Hom.ext
  change (CommAlgCat.restrictScalars f).map (𝟙 e.E) = 𝟙 _
  exact Functor.map_id _ _

/-- The actual composition of original framed morphisms is preserved. -/
@[reassoc]
theorem restrictGround_comp (f : R →+* k) (h : Hom e₁ e₂) (j : Hom e₂ e₃) :
    (h.comp j).restrictGround f = (h.restrictGround f).comp (j.restrictGround f) := by
  apply Hom.ext
  change (CommAlgCat.restrictScalars f).map (h.hom ≫ j.hom) =
    (CommAlgCat.restrictScalars f).map h.hom ≫ (CommAlgCat.restrictScalars f).map j.hom
  exact Functor.map_comp _ _ _

/-- Restriction is injective on the original framed morphism space. -/
theorem restrictGround_injective (f : R →+* k) :
    Function.Injective (Hom.restrictGround (e₁ := e₁) (e₂ := e₂) f) := by
  intro h j heq
  apply Hom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  exact congrArg (fun z : Hom (e₁.restrictGround f) (e₂.restrictGround f) =>
    z.hom.hom x) heq

end Hom

/-- The faithful functor changing only the ground ring of actual framed extensions. -/
def restrictGroundFunctor (f : R →+* k) (S : CommAlgCat.{u} k) (M : ModuleCat.{u} ↥S) :
    FramedSquareZeroExtension S M ⥤
      FramedSquareZeroExtension ((CommAlgCat.restrictScalars f).obj S) M where
  obj e := e.restrictGround f
  map h := h.restrictGround f
  map_id e := Hom.restrictGround_id f e
  map_comp h j := Hom.restrictGround_comp f h j

/-- Its faithfulness follows from the unchanged actual algebra functions. -/
instance restrictGroundFunctor_faithful (f : R →+* k) (S : CommAlgCat.{u} k)
    (M : ModuleCat.{u} ↥S) : (restrictGroundFunctor f S M).Faithful where
  map_injective := Hom.restrictGround_injective f

/-- Forgetting the actual projection and framing commutes with native ground restriction. -/
theorem restrictGroundFunctor_forget (f : R →+* k) (S : CommAlgCat.{u} k)
    (M : ModuleCat.{u} ↥S) :
    restrictGroundFunctor f S M ⋙ forget ((CommAlgCat.restrictScalars f).obj S) M =
      forget S M ⋙ CommAlgCat.restrictScalars f := rfl

end CommAlgCat.FramedSquareZeroExtension
