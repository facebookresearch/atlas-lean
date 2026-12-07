/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ReflectedStrongTransformation
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ReflectedStrongTransImageReadback
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Right.Basic

/-!
# The reflected whole strong transformation has its whole image Iso

The original postcomposition naturality readback proves that the same
component counits form an actual invertible modification. Its naturality
holds for every source one-cell, with both component directions retained.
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

private theorem imageNaturality_cancellation
    {a b d e : C} (u : a ⟶ b) (v : d ⟶ e)
    {p p' : b ⟶ e} {q q' : a ⟶ d}
    (kp : p ≅ p') (kq : q ≅ q') (θ : u ≫ p' ≅ q' ≫ v) :
    u ◁ kp.hom ≫ θ.hom =
      (whiskerLeftIso u kp ≪≫ θ ≪≫ whiskerRightIso kq.symm v).hom ≫ kq.hom ▷ v := by
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Category.assoc, ← Bicategory.comp_whiskerRight,
    Iso.inv_hom_id, Bicategory.id_whiskerRight, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The original component image counits form the complete invertible modification to the same whole desired image. -/
def reflectedStrongImageIso : pfWhiskerRight (reflectStrong Q hQ τ c κ) Q ≅ τ :=
  StrongTrans.isoMk κ (by
    intro a b f
    change Q.map (F.map f) ◁ (κ b).hom ≫ (τ.naturality f).hom =
      (reflectedPostcompNaturality Q hQ τ c κ f).hom ≫ (κ a).hom ▷ Q.map (G.map f)
    rw [reflectedPostcompNaturality_readback]
    exact imageNaturality_cancellation (Q.map (F.map f)) (Q.map (G.map f))
      (κ b) (κ a) (τ.naturality f))

/-- The whole forward modification retains exactly the same original component counit. -/
theorem reflectedStrongImageIso_hom_app (a : A) :
    (reflectedStrongImageIso Q hQ τ c κ).hom.as.app a = (κ a).hom := rfl

/-- Its inverse retains the same original opposite counit component. -/
theorem reflectedStrongImageIso_inv_app (a : A) :
    (reflectedStrongImageIso Q hQ τ c κ).inv.as.app a = (κ a).inv := rfl

/-- Every source one-cell satisfies the complete image-modification naturality equation. -/
theorem reflectedStrongImageIso_naturality {a b : A} (f : a ⟶ b) :
    (F.comp Q).map f ◁ (reflectedStrongImageIso Q hQ τ c κ).hom.as.app b ≫
      (τ.naturality f).hom =
    ((pfWhiskerRight (reflectStrong Q hQ τ c κ) Q).naturality f).hom ≫
      (reflectedStrongImageIso Q hQ τ c κ).hom.as.app a ▷ (G.comp Q).map f :=
  (reflectedStrongImageIso Q hQ τ c κ).hom.as.naturality f

end CategoryTheory.Pseudofunctor
