/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTransComponentTransportCoherence

/-!
# Actual strong-transformation components reflected through a native Hom functor

The actual image transformation and retained component isomorphisms
supply each complete image naturality square. The SAME fully faithful
local Hom functor lifts that square, retaining both inverse triangles.
No desired source transformation or coherence law is supplied.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe uA vA wA uB vB wB uC vC wC

open CategoryTheory Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {F G : A ⥤ᵖ B} (Q : B ⥤ᵖ C)
  (hQ : ∀ a b, (Q.toPrelaxFunctor.mapFunctor a b).FullyFaithful)
  (τ : F.comp Q ⟶ G.comp Q)
  (c : ∀ a, F.obj a ⟶ G.obj a) (κ : ∀ a, Q.map (c a) ≅ τ.app a)

/-- The actual image transformation has exactly the original forward images of the supplied components. -/
def reflectionImage : F.comp Q ⟶ G.comp Q :=
  StrongTrans.componentTransport τ (fun a => Q.map (c a)) κ

/-- The full image naturality square retains BOTH original native compositor comparisons. -/
def reflectedNaturalityImage {a b : A} (f : a ⟶ b) :
    Q.map (F.map f ≫ c b) ≅ Q.map (c a ≫ G.map f) :=
  Q.mapComp (F.map f) (c b) ≪≫ (reflectionImage Q τ c κ).naturality f ≪≫
    (Q.mapComp (c a) (G.map f)).symm

/-- The SAME fully faithful original Hom functor lifts the complete image square. -/
def reflectedNaturality {a b : A} (f : a ⟶ b) : F.map f ≫ c b ≅ c a ≫ G.map f :=
  (hQ (F.obj a) (G.obj b)).preimageIso (reflectedNaturalityImage Q τ c κ f)

/-- The reflected forward square has literally the SAME full image naturality paste. -/
theorem reflectedNaturality_hom {a b : A} (f : a ⟶ b) :
    Q.map₂ (reflectedNaturality Q hQ τ c κ f).hom =
      (reflectedNaturalityImage Q τ c κ f).hom :=
  (hQ (F.obj a) (G.obj b)).map_preimage _

/-- The actual reverse retains the inverse of that SAME complete image square. -/
theorem reflectedNaturality_inv {a b : A} (f : a ⟶ b) :
    Q.map₂ (reflectedNaturality Q hQ τ c κ f).inv =
      (reflectedNaturalityImage Q τ c κ f).inv :=
  (hQ (F.obj a) (G.obj b)).map_preimage _

end CategoryTheory.Pseudofunctor
