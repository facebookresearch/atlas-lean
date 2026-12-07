/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.PartialTotalHorizontalEdges

/-!
# The horizontal chain projection and the same native transgression

The degree-two homology map of the original horizontal chain projection
lands in the kernel of the differential on this bicomplex's native
second page. The calculation uses the same five-term edge and its
actual native kernel factor.
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (B : HomologicalComplex₂ C (.down ℕ) (.down ℕ))

local notation "S" => B.partialTotalSpectralObject.spectralSequence
  CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

example :
    (B.partialTotalSpectralAbutmentHomologyIso 2).hom ≫
        HomologicalComplex.homologyMap B.horizontalProjection 2 ≫
        (B.partialTotalSecondPageVerticalHomologyIso 2 0).inv ≫
        (S.page 2).d (2, 0) (0, 1) = 0 := by
  have h := congrArg (fun f => f ≫ (S.page 2).d (2, 0) (0, 1))
    B.partialTotalFiveTermFirst_eq_horizontalProjection
  have hz : B.partialTotalFiveTermFirst ≫ (S.page 2).d (2, 0) (0, 1) = 0 := by
    change
      (B.partialTotalH2LastColumnProjection ≫
        ((CategoryTheory.SpectralSequence.firstQuadrantD2KernelIso S).hom ≫
          kernel.ι (CategoryTheory.SpectralSequence.firstQuadrantD2 S))) ≫
        CategoryTheory.SpectralSequence.firstQuadrantD2 S = 0
    simp only [Category.assoc, kernel.condition, Category.comp_zero]
  simpa only [Category.assoc] using h.symm.trans hz

end
