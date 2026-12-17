/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Abelian.Projective.LocalMappedResolutionNaturality

/-!
**Actual composition of two locally mapped supplied projective models.**

Let $F_1:C\to D$ and $F_2:D\to E$ be additive between abelian categories.
Fix a projective resolution $P$ of $X$. Assume the image terms and mapped
augmentation under $F_1$ give the constructed local model $Q_1$ of $F_1(X)$,
and the image terms and mapped augmentation of this particular $Q_1$ under $F_2$
give the second local model.

The native mapped-complex composition comparison identifies its augmentation
with the mapped augmentation of $P$ under $F_2\circ F_1$. Hence projectivity and
the composite augmentation quasi-isomorphism are earned from the two stage data.
The resulting native comparison lies over the identity of $F_2(F_1(X))$.
No global exactness of either functor is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ProjectiveResolution

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F₁ : C ⥤ D) (F₂ : D ⥤ E) [F₁.Additive] [F₂.Additive]
  {X : C} (P : ProjectiveResolution X)
  (hP₁ : ∀ i : ℕ, Projective (F₁.obj (P.complex.X i)))
  (hπ₁ : QuasiIso (localMappedAugmentation F₁ P))

/-- **The two actual mapped augmentations satisfy native composition.**

Let $Q_1$ be the locally mapped model under $F_1$. The native comparison
from $F_2(F_1(P))$ to $(F_2\circ F_1)(P)$ intertwines the composite mapped
augmentation with the augmentation obtained by mapping $Q_1$ under $F_2$.
The single-object target is the original $F_2(F_1(X))[0]$.

Source: derived here.
-/
theorem localMappedAugmentation_comp :
    let I := (Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ F₂)) (.down ℕ)).app P.complex
    I.hom ≫ localMappedAugmentation (F₁ ⋙ F₂) P =
      localMappedAugmentation F₂ (localMappedResolution F₁ P hP₁ hπ₁) := by
  dsimp only
  apply (ChainComplex.toSingle₀Equiv _ _).injective
  apply Subtype.ext
  change (𝟙 _) ≫ (F₂.map (F₁.map (P.π.f 0)) ≫ 𝟙 _) =
    F₂.map (F₁.map (P.π.f 0) ≫ 𝟙 _) ≫ 𝟙 _
  simp only [Category.comp_id, Category.id_comp]

variable
  (hP₂ : ∀ i : ℕ, Projective (F₂.obj ((localMappedResolution F₁ P hP₁ hπ₁).complex.X i)))
  (hπ₂ : QuasiIso (localMappedAugmentation F₂ (localMappedResolution F₁ P hP₁ hπ₁)))

/-- **Composite image-term projectivity from the two local models.**

Projectivity of every $F_2(Q_{1,i})$ is exactly projectivity of
$(F_2\circ F_1)(P_i)$, because $Q_1$ has the original mapped chain complex.

Source: derived here.
-/
theorem localMappedResolution_comp_projective (i : ℕ) :
    Projective ((F₁ ⋙ F₂).obj (P.complex.X i)) := hP₂ i

/-- **Composite augmentation quasi-isomorphism from the second local model.**

The actual second-stage augmentation is a quasi-isomorphism by hypothesis.
Its native comparison with the composite augmentation is an isomorphism of
chain complexes, so the composite augmentation is a quasi-isomorphism as well.

Source: derived here.
-/
theorem localMappedResolution_comp_quasiIso :
    QuasiIso (localMappedAugmentation (F₁ ⋙ F₂) P) := by
  let I := (Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ F₂)) (.down ℕ)).app P.complex
  have he : localMappedAugmentation (F₁ ⋙ F₂) P =
      I.inv ≫ localMappedAugmentation F₂ (localMappedResolution F₁ P hP₁ hπ₁) := by
    calc
      _ = I.inv ≫ (I.hom ≫ localMappedAugmentation (F₁ ⋙ F₂) P) := by
        rw [← Category.assoc, I.inv_hom_id, Category.id_comp]
      _ = _ := by rw [localMappedAugmentation_comp F₁ F₂ P hP₁ hπ₁]
  letI : QuasiIso (localMappedAugmentation F₂ (localMappedResolution F₁ P hP₁ hπ₁)) := hπ₂
  rw [he]
  infer_instance

/-- **Constructed native comparison of the iterated and composite local models.**

Map $Q_1$ locally under $F_2$ and map $P$ locally under $F_2\circ F_1$.
The native mapped-complex composition comparison gives a projective-resolution
morphism between them over the identity of $F_2(F_1(X))$.
Both composite structural hypotheses are the earned stage-data conclusions.

Source: derived here.
-/
def localMappedResolutionCompHom :
    Hom (localMappedResolution F₂ (localMappedResolution F₁ P hP₁ hπ₁) hP₂ hπ₂)
      (localMappedResolution (F₁ ⋙ F₂) P
        (localMappedResolution_comp_projective F₁ F₂ P hP₁ hπ₁ hP₂)
        (localMappedResolution_comp_quasiIso F₁ F₂ P hP₁ hπ₁ hπ₂))
      (𝟙 ((F₁ ⋙ F₂).obj X)) where
  hom := ((Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ F₂)) (.down ℕ)).app P.complex).hom
  hom_f_zero_comp_π_f_zero := by
    have h := congrArg (fun f => f.f 0) (localMappedAugmentation_comp F₁ F₂ P hP₁ hπ₁)
    simpa only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero,
      Category.comp_id] using h

/-- **Actual degreewise identity of the local composition comparison.**

In every natural degree $n$, the constructed model comparison has the
identity map of $F_2(F_1(P_n))$. The statement records the native comparison component.

Source: derived here.
-/
theorem localMappedResolutionCompHom_hom_f (n : ℕ) :
    (localMappedResolutionCompHom F₁ F₂ P hP₁ hπ₁ hP₂ hπ₂).hom.f n =
      𝟙 (F₂.obj (F₁.obj (P.complex.X n))) := rfl

end CategoryTheory.ProjectiveResolution
