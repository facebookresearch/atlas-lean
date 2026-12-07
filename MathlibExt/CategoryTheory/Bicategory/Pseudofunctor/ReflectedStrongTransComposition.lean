/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ReflectedStrongTransNativeImages
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ReflectedStrongTransImageReadback
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.CompositorTriplePasting

/-!
# Composition coherence reflected from the SAME actual native image

The whole image composition equation is pasted with its original
compositor caps. Their inverse triangles and the actual triple move
recover the source two-square equation. The SAME faithful native Hom
functor reflects it without a source coherence premise.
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

set_option backward.isDefEq.respectTransparency false in
/-- The SAME reflected naturality squares obey the actual source composition law. -/
theorem reflectedNaturality_composition {a b d : A} (f : a ⟶ b) (g : b ⟶ d) :
    (reflectedNaturality Q hQ τ c κ (f ≫ g)).hom ≫ c a ◁ (G.mapComp f g).hom =
      (F.mapComp f g).hom ▷ c d ≫ (α_ _ _ _).hom ≫
        F.map f ◁ (reflectedNaturality Q hQ τ c κ g).hom ≫
          (α_ _ _ _).inv ≫ (reflectedNaturality Q hQ τ c κ f).hom ▷ G.map g ≫
            (α_ _ _ _).hom := by
  apply (hQ (F.obj a) (G.obj d)).map_injective
  change Q.map₂ _ = Q.map₂ _
  simp only [PrelaxFunctor.map₂_comp, Q.map₂_whisker_left, Q.map₂_whisker_right,
    Q.map₂_associator, Category.assoc, Iso.inv_hom_id_assoc]
  have hi := nativeReflectionNaturality_composition Q τ c κ f g
  have hr {i j : A} (p : i ⟶ j) :
      reflectedPostcompNaturality Q hQ τ c κ p = nativeReflectionNaturality Q τ c κ p :=
    reflectedPostcompNaturality_readback Q hQ τ c κ p
  rw [← hr (f ≫ g), ← hr f, ← hr g] at hi
  have hIso {i j : B} {p q : i ⟶ j} (e : p ≅ q) : (Q.map₂Iso e).hom = Q.map₂ e.hom := rfl
  simp only [reflectedPostcompNaturality, Iso.trans, Iso.symm, hIso,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc] at hi
  rw [← cancel_epi (Q.mapComp (F.map (f ≫ g)) (c d)).hom,
    ← cancel_mono (Q.map (c a) ◁ (Q.mapComp (G.map f) (G.map g)).inv),
    ← cancel_mono (Q.mapComp (c a) (G.map f ≫ G.map g)).inv] at hi
  simp only [Iso.hom_inv_id_assoc, Category.assoc, ← whiskerLeft_comp,
    Iso.hom_inv_id, Category.comp_id] at hi
  rw [compositorTripleSwap_assoc Q (F.map f) (c b) (G.map g)]
  exact hi

end CategoryTheory.Pseudofunctor
