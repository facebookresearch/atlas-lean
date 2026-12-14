/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntVerticalRowComparisonHomotopy
public import MathlibExt.Algebra.Homology.Embedding.RestrictionHomotopy

/-!
# Compatible CE comparison homotopies on the full integer bicomplex

The actual nonnegative vertical row homotopy extends by the native zero
extension. Negative resolution rows vanish by the original CE record, so
the original stupid-truncation projection is invertible. Its naturality
returns a homotopy of the original full-integer bicomplex maps in the
category of whole horizontal rows.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A B : ChainComplex C ℤ}

/-- The original negative-resolution vanishing gives strict support of the
vertical row complex on the actual n ↦ n embedding. -/
instance flip_isStrictlySupported (Q : CartanEilenbergResolutionInt A) :
    Q.bicomplex.flip.IsStrictlySupported ComplexShape.embeddingDownNatToInt where
  isZero q hq := by
    have hneg : q < 0 := (ComplexShape.notMem_range_embeddingDownNatToInt_iff q).mp hq
    rw [IsZero.iff_id_eq_zero]
    apply HomologicalComplex.hom_ext
    intro p
    change 𝟙 ((Q.bicomplex.X p).X q) = 0
    exact (Q.vanishes p q hneg).eq_of_src _ _

/-- The actual map of the nonnegative vertical complexes of whole rows. -/
def verticalRowsMap (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (w : P.bicomplex ⟶ Q.bicomplex) :
    P.verticalRows ⟶ Q.verticalRows :=
  (ComplexShape.embeddingDownNatToInt.restrictionFunctor (ChainComplex C ℤ)).map
    ((flipFunctor C (.down ℤ) (.down ℤ)).map w)

@[simp]
theorem verticalRowsMap_f_zero (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (w : P.bicomplex ⟶ Q.bicomplex) :
    (P.verticalRowsMap Q w).f 0 = colZeroMap w := rfl

/-- Two actual augmented CE maps with the same original augmentation are
homotopic by compatible horizontal chain maps on the full integer grid. -/
def verticalComparisonHomotopy (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (w₁ w₂ : P.bicomplex ⟶ Q.bicomplex)
    (h : colZeroMap w₁ ≫ Q.aug = colZeroMap w₂ ≫ Q.aug) :
    Homotopy ((flipFunctor C (.down ℤ) (.down ℤ)).map w₁)
      ((flipFunctor C (.down ℤ) (.down ℤ)).map w₂) := by
  have hn := verticalRowsHomotopyOfSameAugmentation P Q
    (P.verticalRowsMap Q w₁) (P.verticalRowsMap Q w₂) (by
      change colZeroMap w₁ ≫ Q.aug = colZeroMap w₂ ≫ Q.aug
      exact h)
  exact Homotopy.ofRestriction ComplexShape.embeddingDownNatToInt hn

/-- Actual CE comparisons over the same original chain map have the
constructed vertical homotopy; the original augmentation squares are retained. -/
def verticalComparisonHomotopyOver (P : CartanEilenbergResolutionInt A)
    (Q : CartanEilenbergResolutionInt B) (f : A ⟶ B)
    (w₁ w₂ : P.bicomplex ⟶ Q.bicomplex)
    (h₁ : colZeroMap w₁ ≫ Q.aug = P.aug ≫ f)
    (h₂ : colZeroMap w₂ ≫ Q.aug = P.aug ≫ f) :
    Homotopy ((flipFunctor C (.down ℤ) (.down ℤ)).map w₁)
      ((flipFunctor C (.down ℤ) (.down ℤ)).map w₂) :=
  verticalComparisonHomotopy P Q w₁ w₂ (h₁.trans h₂.symm)

end CategoryTheory.CartanEilenbergResolutionInt
