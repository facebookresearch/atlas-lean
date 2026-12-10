/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.GroundRestriction.MixedMaps

/-!
# Identity and composition of framed ground restriction

MathlibExt's existing commutative-algebra restriction isomorphisms compare
direct and iterated ground restriction. Their actual components lift to
base-relative framed maps with the original coefficient function and kernel
framing. Both directions, inverse identities and naturality retain the
native algebra isomorphisms. No comparison is supplied as a hypothesis.
-/

@[expose] public noncomputable section

universe uR uK uk u

open CategoryTheory

namespace CommAlgCat.FramedSquareZeroExtension

variable {R : Type uR} {K : Type uK} {k : Type uk}
  [CommRing R] [CommRing K] [CommRing k]
  {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}

/-- The actual native direct-to-iterated restriction isomorphism of the base. -/
def restrictGroundCompBaseIso (f : R →+* K) (g : K →+* k) (S : CommAlgCat.{u} k) :
    (CommAlgCat.restrictScalars (g.comp f)).obj S ≅
      (CommAlgCat.restrictScalars f).obj ((CommAlgCat.restrictScalars g).obj S) :=
  (CommAlgCat.restrictScalarsCompIso f g).app S

/-- Native coefficient restriction through the actual identity-function base comparison. -/
def restrictGroundCompCoefficient (f : R →+* K) (g : K →+* k) (M : ModuleCat.{u} ↥S) :
    M ⟶ (ModuleCat.restrictScalars (restrictGroundCompBaseIso f g S).hom.hom.toRingHom).obj M :=
  ModuleCat.ofHom
    { toFun := fun m => m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The direct-to-iterated actual framed map uses the native extending-algebra component. -/
def restrictGroundComp (f : R →+* K) (g : K →+* k) (e : FramedSquareZeroExtension S M) :
    BaseHom (restrictGroundCompBaseIso f g S).hom (restrictGroundCompCoefficient f g M)
      (e.restrictGround (g.comp f)) ((e.restrictGround g).restrictGround f) where
  hom := ((CommAlgCat.restrictScalarsCompIso f g).app e.E).hom
  comm := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    rfl
  frame x hx := by
    apply congrArg e.kerIso
    apply Subtype.ext
    rfl

/-- Direct and iterated restrictions keep the same actual extending-ring element. -/
@[simp]
theorem restrictGroundComp_apply (f : R →+* K) (g : K →+* k)
    (e : FramedSquareZeroExtension S M) (x : ↥e.E) :
    (restrictGroundComp f g e).hom.hom x = x := rfl

/-- The inverse coefficient comparison is the original actual coefficient function. -/
def restrictGroundCompInvCoefficient (f : R →+* K) (g : K →+* k) (M : ModuleCat.{u} ↥S) :
    M ⟶ (ModuleCat.restrictScalars (restrictGroundCompBaseIso f g S).inv.hom.toRingHom).obj M :=
  ModuleCat.ofHom
    { toFun := fun m => m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The inverse actual framed map retains the inverse native restriction component. -/
def restrictGroundCompInv (f : R →+* K) (g : K →+* k) (e : FramedSquareZeroExtension S M) :
    BaseHom (restrictGroundCompBaseIso f g S).inv (restrictGroundCompInvCoefficient f g M)
      ((e.restrictGround g).restrictGround f) (e.restrictGround (g.comp f)) where
  hom := ((CommAlgCat.restrictScalarsCompIso f g).app e.E).inv
  comm := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    rfl
  frame x hx := by
    apply congrArg e.kerIso
    apply Subtype.ext
    rfl

/-- The inverse comparison retains the actual extending-ring element. -/
@[simp]
theorem restrictGroundCompInv_apply (f : R →+* K) (g : K →+* k)
    (e : FramedSquareZeroExtension S M) (x : ↥e.E) :
    (restrictGroundCompInv f g e).hom.hom x = x := rfl

/-- The two actual extending-algebra comparison maps are native inverses. -/
theorem restrictGroundComp_hom_inv_id (f : R →+* K) (g : K →+* k)
    (e : FramedSquareZeroExtension S M) :
    (restrictGroundComp f g e).hom ≫ (restrictGroundCompInv f g e).hom =
      𝟙 (e.restrictGround (g.comp f)).E :=
  ((CommAlgCat.restrictScalarsCompIso f g).app e.E).hom_inv_id

/-- The inverse order is the native iterated-restriction identity. -/
theorem restrictGroundComp_inv_hom_id (f : R →+* K) (g : K →+* k)
    (e : FramedSquareZeroExtension S M) :
    (restrictGroundCompInv f g e).hom ≫ (restrictGroundComp f g e).hom =
      𝟙 ((e.restrictGround g).restrictGround f).E :=
  ((CommAlgCat.restrictScalarsCompIso f g).app e.E).inv_hom_id

/-- The direct-to-iterated actual extending-algebra square is natural in the framed map. -/
@[reassoc]
theorem restrictGroundComp_naturality (f : R →+* K) (g : K →+* k)
    {e₁ e₂ : FramedSquareZeroExtension S M} (h : e₁ ⟶ e₂) :
    (h.restrictGround (g.comp f)).hom ≫ (restrictGroundComp f g e₂).hom =
      (restrictGroundComp f g e₁).hom ≫ ((h.restrictGround g).restrictGround f).hom := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  rfl

/-- The actual native restriction identity isomorphism of the base. -/
def restrictGroundIdBaseIso (S : CommAlgCat.{u} k) :
    (CommAlgCat.restrictScalars (RingHom.id k)).obj S ≅ S :=
  (CommAlgCat.restrictScalarsIdIso k).app S

/-- The native coefficient comparison for the actual ground identity. -/
def restrictGroundIdCoefficient (M : ModuleCat.{u} ↥S) :
    M ⟶ (ModuleCat.restrictScalars (restrictGroundIdBaseIso S).hom.hom.toRingHom).obj M :=
  ModuleCat.ofHom
    { toFun := fun m => m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The ground identity lifts the native algebra comparison to its original framed map. -/
def restrictGroundId (e : FramedSquareZeroExtension S M) :
    BaseHom (restrictGroundIdBaseIso S).hom (restrictGroundIdCoefficient M)
      (e.restrictGround (RingHom.id k)) e where
  hom := ((CommAlgCat.restrictScalarsIdIso k).app e.E).hom
  comm := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    rfl
  frame x hx := by
    apply congrArg e.kerIso
    apply Subtype.ext
    rfl

/-- The actual ground identity has the original extending-ring value. -/
@[simp]
theorem restrictGroundId_apply (e : FramedSquareZeroExtension S M) (x : ↥e.E) :
    e.restrictGroundId.hom.hom x = x := rfl

/-- The actual identity comparison is natural in the original framed map. -/
@[reassoc]
theorem restrictGroundId_naturality {e₁ e₂ : FramedSquareZeroExtension S M} (h : e₁ ⟶ e₂) :
    (h.restrictGround (RingHom.id k)).hom ≫ e₂.restrictGroundId.hom =
      e₁.restrictGroundId.hom ≫ h.hom := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  rfl

end CommAlgCat.FramedSquareZeroExtension
