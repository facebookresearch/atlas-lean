/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Abelian.Projective.LocalMappedResolutionComposition
public import MathlibExt.CategoryTheory.Abelian.Ext.LocalMappedProjectiveAdjunction

/-!
**Composition of locally derived adjunctions through actual mapped models.**

Let $F_1\dashv G_1$ and $F_2\dashv G_2$ be additive adjunctions between
abelian categories. Fix a supplied projective resolution $P$ and local image-projectivity
and augmentation quasi-isomorphism data for $F_1(P)$, then for $F_2$ of that actual model.

The composite local Ext adjunction equals the two stage Ext adjunctions in their
native order. The composite structural hypotheses are earned from the stage data,
and its model is compared with the actual iterated model by the constructed
resolution morphism over the identity. The proof uses native Ext generators and
the composite Hom adjunction, retaining every natural degree and native shift sign.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.Adjunction

universe uC vC uD vD uE vE wC wD wE

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  {F₁ : C ⥤ D} {G₁ : D ⥤ C} [F₁.Additive]
  {F₂ : D ⥤ E} {G₂ : E ⥤ D} [F₂.Additive]
  (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) {X : C} (P : ProjectiveResolution X)
  (hP₁ : ∀ i : ℕ, Projective (F₁.obj (P.complex.X i)))
  (hπ₁ : HomologicalComplex.QuasiIso (ProjectiveResolution.localMappedAugmentation F₁ P))
  (hP₂ : ∀ i : ℕ, Projective (F₂.obj
    ((ProjectiveResolution.localMappedResolution F₁ P hP₁ hπ₁).complex.X i)))
  (hπ₂ : HomologicalComplex.QuasiIso (ProjectiveResolution.localMappedAugmentation F₂
    (ProjectiveResolution.localMappedResolution F₁ P hP₁ hπ₁)))

/-- **Native generators agree between the actual iterated and composite models.**

For a closed coefficient map $f:F_2(F_1(P_n))\to Y$, the native Ext generators
computed with the composite and iterated local models are equal. The comparison
is the actual resolution morphism over the identity, with identity degreewise components.

Source: derived here.
-/
theorem localMappedResolution_composite_extMk (Y : E) (n : ℕ)
    (f : F₂.obj (F₁.obj (P.complex.X n)) ⟶ Y)
    (hf : (F₁ ⋙ F₂).map (P.complex.d (n + 1) n) ≫ f = 0) :
    (ProjectiveResolution.localMappedResolution (F₁ ⋙ F₂) P
      (ProjectiveResolution.localMappedResolution_comp_projective F₁ F₂ P hP₁ hπ₁ hP₂)
      (ProjectiveResolution.localMappedResolution_comp_quasiIso F₁ F₂ P hP₁ hπ₁ hπ₂)).extMk
        f (n + 1) rfl hf =
      (ProjectiveResolution.localMappedResolution F₂
        (ProjectiveResolution.localMappedResolution F₁ P hP₁ hπ₁) hP₂ hπ₂).extMk
          f (n + 1) rfl hf := by
  have h := ProjectiveResolution.mk₀_comp_extMk f (n + 1) rfl hf
    (ProjectiveResolution.localMappedResolutionCompHom F₁ F₂ P hP₁ hπ₁ hP₂ hπ₂)
  simpa only [Ext.mk₀_id_comp, ProjectiveResolution.localMappedResolutionCompHom_hom_f,
    Category.id_comp] using h

/-- **Composition of the actual locally derived Ext adjunctions.**

For every natural degree $n$ and class in
$\operatorname{Ext}^n_E(F_2(F_1(X)),Y)$, the composite local Ext comparison
equals the $F_2\dashv G_2$ comparison on the actual first mapped model followed
by the $F_1\dashv G_1$ comparison on $P$.
No exact functor or expected Ext comparison isomorphism is an assumption.

Source: derived here.
-/
theorem extAddEquivOfLocalMappedResolution_comp (Y : E) (n : ℕ)
    (e : Ext.{wE} ((F₁ ⋙ F₂).obj X) Y n) :
    (adj₁.comp adj₂).extAddEquivOfLocalMappedResolution P
        (ProjectiveResolution.localMappedResolution_comp_projective F₁ F₂ P hP₁ hπ₁ hP₂)
        (ProjectiveResolution.localMappedResolution_comp_quasiIso F₁ F₂ P hP₁ hπ₁ hπ₂) Y n e =
      adj₁.extAddEquivOfLocalMappedResolution P hP₁ hπ₁ (G₂.obj Y) n
        (adj₂.extAddEquivOfLocalMappedResolution
          (ProjectiveResolution.localMappedResolution F₁ P hP₁ hπ₁) hP₂ hπ₂ Y n e) := by
  obtain ⟨f, hf, rfl⟩ :=
    (ProjectiveResolution.localMappedResolution (F₁ ⋙ F₂) P
      (ProjectiveResolution.localMappedResolution_comp_projective F₁ F₂ P hP₁ hπ₁ hP₂)
      (ProjectiveResolution.localMappedResolution_comp_quasiIso F₁ F₂ P hP₁ hπ₁ hπ₂)).extMk_surjective
        e (n + 1) rfl
  rw [extAddEquivOfLocalMappedResolution_extMk,
    localMappedResolution_composite_extMk P hP₁ hπ₁ hP₂ hπ₂,
    extAddEquivOfLocalMappedResolution_extMk, extAddEquivOfLocalMappedResolution_extMk,
    Adjunction.comp_homEquiv]
  rfl

end CategoryTheory.Adjunction
