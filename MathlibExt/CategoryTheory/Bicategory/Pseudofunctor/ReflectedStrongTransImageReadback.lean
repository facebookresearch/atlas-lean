/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ReflectedStrongTransComponents

/-!
# Exact full postcomposition readback of the reflected native square

The actual native compositor inverse, the SAME lifted square and its
opposite compositor compose to the original image naturality Iso.
Both complete inverse directions are retained.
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

/-- The SAME postcomposition square uses the actual native inverse and forward compositors. -/
def reflectedPostcompNaturality {a b : A} (f : a ⟶ b) :
    Q.map (F.map f) ≫ Q.map (c b) ≅ Q.map (c a) ≫ Q.map (G.map f) :=
  (Q.mapComp (F.map f) (c b)).symm ≪≫
    Q.map₂Iso (reflectedNaturality Q hQ τ c κ f) ≪≫ Q.mapComp (c a) (G.map f)

set_option backward.isDefEq.respectTransparency false in
/-- Both actual image compositor triangles recover the SAME full original naturality Iso. -/
theorem reflectedPostcompNaturality_readback {a b : A} (f : a ⟶ b) :
    reflectedPostcompNaturality Q hQ τ c κ f = (reflectionImage Q τ c κ).naturality f := by
  apply Iso.ext
  change (Q.mapComp (F.map f) (c b)).inv ≫
    Q.map₂ (reflectedNaturality Q hQ τ c κ f).hom ≫ (Q.mapComp (c a) (G.map f)).hom = _
  rw [reflectedNaturality_hom]
  simp only [reflectedNaturalityImage, Iso.trans, Iso.symm, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end CategoryTheory.Pseudofunctor
