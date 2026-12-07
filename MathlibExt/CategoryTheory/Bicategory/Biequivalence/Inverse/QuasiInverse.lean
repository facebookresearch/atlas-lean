/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Unit.StrongTrans
public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Counit.StrongTrans
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.PointwiseInverse

/-!
# The chosen quasi-inverse of a biequivalence

The existing pointwise-equivalence constructor upgrades the chosen unit and
counit StrongTrans values. Together with the chosen inverse pseudofunctor they
form the global quasi-inverse record.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.IsBiequivalence

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F : B ⥤ᵖ C}

/-- Pointwise adjoint equivalences assemble the chosen unit StrongTrans into a
global pseudofunctor equivalence without changing its forward data. -/
noncomputable def inverseUnitEquivalence
    (hF : F.IsBiequivalence) :
    Bicategory.Equivalence
      (F.comp (inversePseudofunctor hF)) (Pseudofunctor.id B) :=
  Pseudofunctor.StrongTrans.pointwiseEquivalence
    (inverseUnitStrongTrans hF)
    (fun b => unitPointEquivalence hF b)
    (fun _ => rfl)

@[simp]
theorem inverseUnitEquivalence_hom
    (hF : F.IsBiequivalence) :
    (inverseUnitEquivalence hF).hom = inverseUnitStrongTrans hF :=
  rfl

@[simp]
theorem inverseUnitEquivalence_app
    (hF : F.IsBiequivalence) (b : B) :
    (inverseUnitEquivalence hF).hom.app b =
      (unitPointEquivalence hF b).hom :=
  rfl

/-- Pointwise chosen object equivalences assemble the existing counit
StrongTrans into a global pseudofunctor equivalence. -/
noncomputable def inverseCounitEquivalence
    (hF : F.IsBiequivalence) :
    Bicategory.Equivalence
      ((inversePseudofunctor hF).comp F) (Pseudofunctor.id C) :=
  Pseudofunctor.StrongTrans.pointwiseEquivalence
    (inverseCounitStrongTrans hF)
    (fun c => objObjPreimageEquivalence hF c)
    (fun _ => rfl)

@[simp]
theorem inverseCounitEquivalence_hom
    (hF : F.IsBiequivalence) :
    (inverseCounitEquivalence hF).hom = inverseCounitStrongTrans hF :=
  rfl

@[simp]
theorem inverseCounitEquivalence_app
    (hF : F.IsBiequivalence) (c : C) :
    (inverseCounitEquivalence hF).hom.app c =
      (objObjPreimageEquivalence hF c).hom :=
  rfl

/-- The chosen global quasi-inverse reuses the exact inverse pseudofunctor and
the two forward comparisons assembled above. -/
noncomputable def chosenQuasiInverse
    (hF : F.IsBiequivalence) : F.QuasiInverse where
  inverse := inversePseudofunctor hF
  unitEquiv := inverseUnitEquivalence hF
  counitEquiv := inverseCounitEquivalence hF

@[simp]
theorem chosenQuasiInverse_inverse
    (hF : F.IsBiequivalence) :
    (chosenQuasiInverse hF).inverse = inversePseudofunctor hF :=
  rfl

@[simp]
theorem chosenQuasiInverse_unitEquiv
    (hF : F.IsBiequivalence) :
    (chosenQuasiInverse hF).unitEquiv = inverseUnitEquivalence hF :=
  rfl

@[simp]
theorem chosenQuasiInverse_counitEquiv
    (hF : F.IsBiequivalence) :
    (chosenQuasiInverse hF).counitEquiv = inverseCounitEquivalence hF :=
  rfl

/-- Every biequivalence has the chosen quasi-inverse constructed above. -/
theorem hasQuasiInverse (hF : F.IsBiequivalence) : F.HasQuasiInverse :=
  ⟨chosenQuasiInverse hF⟩

end CategoryTheory.Pseudofunctor.IsBiequivalence

namespace CategoryTheory.Pseudofunctor

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The local/biessential and chosen-quasi-inverse formulations of
biequivalence are equivalent. -/
theorem isBiequivalence_iff_hasQuasiInverse (F : B ⥤ᵖ C) :
    F.IsBiequivalence ↔ F.HasQuasiInverse :=
  ⟨fun hF => hF.hasQuasiInverse,
   fun hQ => hQ.isBiequivalence⟩

end CategoryTheory.Pseudofunctor
