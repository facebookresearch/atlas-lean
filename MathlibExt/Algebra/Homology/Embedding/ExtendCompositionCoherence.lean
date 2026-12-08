/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Embedding.CompositionClosure
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-!
# Associativity and homotopy naturality of zero extension

The comparison from successive zero extensions to extension along the
composite embedding satisfies associativity for three embeddings.

For relation-reflecting embeddings, the same comparisons intertwine
the components of successively extended chain homotopies with those
extended along the composite.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w₀ w₁ w₂ w₃

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
  {I₀ : Type w₀} {I₁ : Type w₁} {I₂ : Type w₂} {I₃ : Type w₃}
  {c₀ : ComplexShape I₀} {c₁ : ComplexShape I₁}
  {c₂ : ComplexShape I₂} {c₃ : ComplexShape I₃}
  (K : HomologicalComplex C c₀)
  (e₁ : c₀.Embedding c₁) (e₂ : c₁.Embedding c₂) (e₃ : c₂.Embedding c₃)

/-- The two comparison paths from three successive zero extensions
to extension along the composite embedding agree. -/
@[reassoc]
theorem extendCompIso_assoc_hom :
    extendMap (extendCompIso K e₁ e₂).hom e₃ ≫
        (extendCompIso K (e₁.comp e₂) e₃).hom =
      (extendCompIso (K.extend e₁) e₂ e₃).hom ≫
        (extendCompIso K e₁ (e₂.comp e₃)).hom := by
  ext i₃
  by_cases hi : ∃ i₀, e₃.f (e₂.f (e₁.f i₀)) = i₃
  · obtain ⟨i₀, rfl⟩ := hi
    have h₁₂ : (extendCompIso K e₁ e₂).hom.f (e₂.f (e₁.f i₀)) =
        (extendCompSourceXIso K e₁ e₂ i₀ (e₂.f (e₁.f i₀)) rfl).hom ≫
          (K.extendXIso (e₁.comp e₂) rfl).inv :=
      extendCompIsoOfEq_hom_f K e₁ e₂ (e₁.comp e₂) (fun _ => rfl)
        i₀ (e₂.f (e₁.f i₀)) rfl
    have h₁₂₃ : (extendCompIso K (e₁.comp e₂) e₃).hom.f
        (e₃.f (e₂.f (e₁.f i₀))) =
        (extendCompSourceXIso K (e₁.comp e₂) e₃ i₀
          (e₃.f (e₂.f (e₁.f i₀))) rfl).hom ≫
          (K.extendXIso ((e₁.comp e₂).comp e₃) rfl).inv :=
      extendCompIsoOfEq_hom_f K (e₁.comp e₂) e₃ ((e₁.comp e₂).comp e₃)
        (fun _ => rfl) i₀ (e₃.f (e₂.f (e₁.f i₀))) rfl
    have h₂₃ : (extendCompIso (K.extend e₁) e₂ e₃).hom.f
        (e₃.f (e₂.f (e₁.f i₀))) =
        (extendCompSourceXIso (K.extend e₁) e₂ e₃ (e₁.f i₀)
          (e₃.f (e₂.f (e₁.f i₀))) rfl).hom ≫
          ((K.extend e₁).extendXIso (e₂.comp e₃) rfl).inv :=
      extendCompIsoOfEq_hom_f (K.extend e₁) e₂ e₃ (e₂.comp e₃)
        (fun _ => rfl) (e₁.f i₀) (e₃.f (e₂.f (e₁.f i₀))) rfl
    have h₁₂₃' : (extendCompIso K e₁ (e₂.comp e₃)).hom.f
        (e₃.f (e₂.f (e₁.f i₀))) =
        (extendCompSourceXIso K e₁ (e₂.comp e₃) i₀
          (e₃.f (e₂.f (e₁.f i₀))) rfl).hom ≫
          (K.extendXIso (e₁.comp (e₂.comp e₃)) rfl).inv :=
      extendCompIsoOfEq_hom_f K e₁ (e₂.comp e₃) (e₁.comp (e₂.comp e₃))
        (fun _ => rfl) i₀ (e₃.f (e₂.f (e₁.f i₀))) rfl
    change (extendMap (extendCompIso K e₁ e₂).hom e₃).f
          (e₃.f (e₂.f (e₁.f i₀))) ≫
        (extendCompIso K (e₁.comp e₂) e₃).hom.f (e₃.f (e₂.f (e₁.f i₀))) =
      (extendCompIso (K.extend e₁) e₂ e₃).hom.f (e₃.f (e₂.f (e₁.f i₀))) ≫
        (extendCompIso K e₁ (e₂.comp e₃)).hom.f (e₃.f (e₂.f (e₁.f i₀)))
    rw [extendMap_f _ e₃ rfl, h₁₂, h₁₂₃, h₂₃, h₁₂₃']
    simp [extendCompSourceXIso, Category.assoc]
  · exact (K.isZero_extend_X ((e₁.comp e₂).comp e₃) i₃
      (by simpa only [ComplexShape.Embedding.comp_f, not_exists] using hi)).eq_of_tgt _ _

end HomologicalComplex

namespace Homotopy

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C]
  {I₀ : Type w₀} {I₁ : Type w₁} {I₂ : Type w₂}
  {c₀ : ComplexShape I₀} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  (e₁ : c₀.Embedding c₁) (e₂ : c₁.Embedding c₂)
  [e₁.IsRelIff] [e₂.IsRelIff]
  {K L : HomologicalComplex C c₀} {f g : K ⟶ L}

/-- The zero-extension comparison intertwines the successively extended
homotopy with the homotopy extended along the composite embedding. -/
@[reassoc]
theorem extend_comp_hom_naturality (h : _root_.Homotopy f g) (i₂ j₂ : I₂) :
    (HomologicalComplex.extendCompIso K e₁ e₂).hom.f i₂ ≫
        (h.extend (e₁.comp e₂)).hom i₂ j₂ =
      ((h.extend e₁).extend e₂).hom i₂ j₂ ≫
        (HomologicalComplex.extendCompIso L e₁ e₂).hom.f j₂ := by
  by_cases hi : ∃ i₀, e₂.f (e₁.f i₀) = i₂
  · obtain ⟨i₀, rfl⟩ := hi
    by_cases hj : ∃ j₀, e₂.f (e₁.f j₀) = j₂
    · obtain ⟨j₀, rfl⟩ := hj
      have hK : (HomologicalComplex.extendCompIso K e₁ e₂).hom.f
          (e₂.f (e₁.f i₀)) =
          (HomologicalComplex.extendCompSourceXIso K e₁ e₂ i₀
            (e₂.f (e₁.f i₀)) rfl).hom ≫
            (K.extendXIso (e₁.comp e₂) rfl).inv :=
        HomologicalComplex.extendCompIsoOfEq_hom_f K e₁ e₂ (e₁.comp e₂)
          (fun _ => rfl) i₀ (e₂.f (e₁.f i₀)) rfl
      have hL : (HomologicalComplex.extendCompIso L e₁ e₂).hom.f
          (e₂.f (e₁.f j₀)) =
          (HomologicalComplex.extendCompSourceXIso L e₁ e₂ j₀
            (e₂.f (e₁.f j₀)) rfl).hom ≫
            (L.extendXIso (e₁.comp e₂) rfl).inv :=
        HomologicalComplex.extendCompIsoOfEq_hom_f L e₁ e₂ (e₁.comp e₂)
          (fun _ => rfl) j₀ (e₂.f (e₁.f j₀)) rfl
      rw [hK, hL, extend_hom_eq h (e₁.comp e₂) rfl rfl,
        extend_hom_eq (h.extend e₁) e₂ rfl rfl, extend_hom_eq h e₁ rfl rfl]
      simp [HomologicalComplex.extendCompSourceXIso, Category.assoc]
    · exact (L.isZero_extend_X (e₁.comp e₂) j₂
        (by simpa only [ComplexShape.Embedding.comp_f, not_exists] using hj)).eq_of_tgt _ _
  · exact (HomologicalComplex.isZero_extendExtend_X_of_notMem K e₁ e₂ i₂
      (by simpa only [not_exists] using hi)).eq_of_src _ _

end Homotopy
