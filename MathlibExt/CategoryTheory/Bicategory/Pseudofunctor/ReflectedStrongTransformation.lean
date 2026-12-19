/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ReflectedStrongTransNaturality
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ReflectedStrongTransUnits
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ReflectedStrongTransComposition

/-!
# Genuine strong transformations from actual faithful native images

The SAME retained components and lifted naturality squares assemble
into a standard strong transformation. All three coherence laws are
derived from the actual image transformation and the original native
Hom functors, with no source coherence certificate.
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

/-- The actual standard strong transformation keeps the SAME supplied source components and full lifted squares. -/
def reflectStrong : F ⟶ G where
  app := c
  naturality := reflectedNaturality Q hQ τ c κ
  naturality_naturality := reflectedNaturality_twoCell Q hQ τ c κ
  naturality_id := reflectedNaturality_identity Q hQ τ c κ
  naturality_comp := reflectedNaturality_composition Q hQ τ c κ

/-- Every component is literally the SAME retained original source one-cell. -/
theorem reflectStrong_component (a : A) : (reflectStrong Q hQ τ c κ).app a = c a := rfl

/-- Its complete naturality map is the SAME faithful lift, retaining both inverse triangles. -/
theorem reflectStrong_naturality {a b : A} (f : a ⟶ b) :
    (reflectStrong Q hQ τ c κ).naturality f = reflectedNaturality Q hQ τ c κ f := rfl

end CategoryTheory.Pseudofunctor
