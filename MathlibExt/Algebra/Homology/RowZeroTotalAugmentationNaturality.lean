/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.RowZeroTotalAugmentationToOriginal

/-!
# Naturality of the actual row-zero total augmentation

An original compatible row-zero square induces the same total
augmentation square. The proof reads every original total summand:
resolution degree zero retains the original square, and all other
degrees are killed by the actual augmentation readers.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    [(ComplexShape.down ℤ).TensorSigns]
    {M N : HomologicalComplex₂ C (.down ℤ) (.down ℤ)}
    [M.HasTotal (.down ℤ)] [N.HasTotal (.down ℤ)]
    {A B : ChainComplex C ℤ}

/-- The actual total augmentation preserves the given original row-zero compatibility. -/
@[reassoc]
theorem rowZeroTotalAugmentationToOriginal_naturality
    (α : M.flip.X 0 ⟶ A) (β : N.flip.X 0 ⟶ B)
    (hα : M.flip.d 1 0 ≫ α = 0) (hβ : N.flip.d 1 0 ≫ β = 0)
    (w : M ⟶ N) (f : A ⟶ B)
    (h : ((flipFunctor C (.down ℤ) (.down ℤ)).map w).f 0 ≫ β = α ≫ f) :
    HomologicalComplex₂.total.map w (.down ℤ) ≫
        rowZeroTotalAugmentationToOriginal N B β hβ =
      rowZeroTotalAugmentationToOriginal M A α hα ≫ f := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  by_cases hq : q = 0
  · subst q
    have hp : p = n := by change p + 0 = n at hpq; omega
    subst p
    change M.ιTotal (.down ℤ) n 0 n (add_zero n) ≫
        ((HomologicalComplex₂.total.map w (.down ℤ)).f n ≫
          (rowZeroTotalAugmentationToOriginal N B β hβ).f n) =
      M.ιTotal (.down ℤ) n 0 n (add_zero n) ≫
        ((rowZeroTotalAugmentationToOriginal M A α hα).f n ≫ f.f n)
    rw [← Category.assoc, ιTotal_map, Category.assoc,
      ι_rowZeroTotalAugmentationToOriginal, ← Category.assoc,
      ι_rowZeroTotalAugmentationToOriginal]
    simpa only [HomologicalComplex.comp_f] using congrArg (fun g => g.f n) h
  · change M.ιTotal (.down ℤ) p q n hpq ≫
        ((HomologicalComplex₂.total.map w (.down ℤ)).f n ≫
          (rowZeroTotalAugmentationToOriginal N B β hβ).f n) =
      M.ιTotal (.down ℤ) p q n hpq ≫
        ((rowZeroTotalAugmentationToOriginal M A α hα).f n ≫ f.f n)
    rw [← Category.assoc, ιTotal_map, Category.assoc,
      ι_rowZeroTotalAugmentationToOriginal_ne_zero N B β hβ p q n hq hpq, comp_zero,
      ← Category.assoc, ι_rowZeroTotalAugmentationToOriginal_ne_zero M A α hα p q n hq hpq,
      zero_comp]

end HomologicalComplex₂
