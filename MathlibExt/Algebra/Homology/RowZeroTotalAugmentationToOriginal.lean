/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.RowZeroTotalAugmentation
public import MathlibExt.Algebra.Homology.SingleRowTotalComparison

/-!
# Actual row-zero total augmentation to the original complex

Native totalization of the row-zero map is followed by the earned
single-row total comparison. Its original summand readers give the
stored row map in resolution degree zero and zero in every other
resolution degree. No quasi-isomorphism assertion is made here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    (M : HomologicalComplex₂ C (.down ℤ) (.down ℤ)) (A : ChainComplex C ℤ)
    (α : M.flip.X 0 ⟶ A) (w : M.flip.d 1 0 ≫ α = 0)
    [(ComplexShape.down ℤ).TensorSigns] [M.HasTotal (.down ℤ)]

/-- The native row-zero total map lands in the actual original complex. -/
def rowZeroTotalAugmentationToOriginal : M.total (.down ℤ) ⟶ A := by
  letI : (singleRow (.down ℤ) A).HasTotal (.down ℤ) := singleRowHasTotal (.down ℤ) A
  exact rowZeroTotalAugmentation M A α w ≫ (singleRowTotalIso (.down ℤ) A).hom

/-- The original degree-zero total summand reads the stored row augmentation. -/
@[reassoc]
theorem ι_rowZeroTotalAugmentationToOriginal (n : ℤ) :
    M.ιTotal (.down ℤ) n 0 n (add_zero n) ≫
        (rowZeroTotalAugmentationToOriginal M A α w).f n = α.f n := by
  letI : (singleRow (.down ℤ) A).HasTotal (.down ℤ) := singleRowHasTotal (.down ℤ) A
  change M.ιTotal (.down ℤ) n 0 n (add_zero n) ≫
      ((rowZeroTotalAugmentation M A α w).f n ≫
        (singleRowTotalIso (.down ℤ) A).hom.f n) = α.f n
  rw [← Category.assoc, ι_rowZeroTotalAugmentation, Category.assoc,
    ι_singleRowTotalIso_hom]
  simpa only [HomologicalComplex.comp_f] using
    congrArg (fun f => f.f n) (rowZeroAugmentation_rowZero M A α w)

/-- Every other original resolution-degree summand is killed by the actual augmentation. -/
@[reassoc]
theorem ι_rowZeroTotalAugmentationToOriginal_ne_zero (p q n : ℤ) (hq : q ≠ 0)
    (h : ComplexShape.π (.down ℤ) (.down ℤ) (.down ℤ) (p, q) = n) :
    M.ιTotal (.down ℤ) p q n h ≫
        (rowZeroTotalAugmentationToOriginal M A α w).f n = 0 := by
  letI : (singleRow (.down ℤ) A).HasTotal (.down ℤ) := singleRowHasTotal (.down ℤ) A
  change M.ιTotal (.down ℤ) p q n h ≫
      ((rowZeroTotalAugmentation M A α w).f n ≫
        (singleRowTotalIso (.down ℤ) A).hom.f n) = 0
  rw [← Category.assoc, ι_rowZeroTotalAugmentation_ne_zero M A α w p q n hq h,
    zero_comp]

end HomologicalComplex₂
