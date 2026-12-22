/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntRelativeRowExactness
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntMainRowLifting
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Compatible vertical homotopies of actual CE row maps

The actual augmented and successor row-kernel maps are epic on terms and
cycles. Relative projectivity of each original CE row therefore lifts the
usual recursive comparison defects by whole horizontal chain maps. Native
Homotopy.mkInductive packages the resulting compatible vertical homotopy.
No independent choices of column homotopies are used.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A B : ChainComplex C ℤ} (P : CartanEilenbergResolutionInt A)
  (Q : CartanEilenbergResolutionInt B)

private def liftFirstRow (e : P.verticalRows ⟶ Q.verticalRows)
    (he : e.f 0 ≫ Q.aug = 0) : P.verticalRows.X 0 ⟶ Q.verticalRows.X 1 := by
  letI : ∀ p : ℤ, Epi (Q.firstRowToAugmentationKernel.f p) := fun p => inferInstance
  letI : ∀ p : ℤ, Epi (cyclesMap Q.firstRowToAugmentationKernel p) := fun p => inferInstance
  exact P.liftRowMap 0 Q.firstRowToAugmentationKernel (kernel.lift Q.aug (e.f 0) he)

private theorem liftFirstRow_comp (e : P.verticalRows ⟶ Q.verticalRows)
    (he : e.f 0 ≫ Q.aug = 0) :
    liftFirstRow P Q e he ≫ Q.verticalRows.d 1 0 = e.f 0 := by
  letI : ∀ p : ℤ, Epi (Q.firstRowToAugmentationKernel.f p) := fun p => inferInstance
  letI : ∀ p : ℤ, Epi (cyclesMap Q.firstRowToAugmentationKernel p) := fun p => inferInstance
  change P.liftRowMap 0 Q.firstRowToAugmentationKernel (kernel.lift Q.aug (e.f 0) he) ≫
    Q.verticalRows.d 1 0 = e.f 0
  rw [← Q.firstRowToAugmentationKernel_ι, ← Category.assoc, P.liftRowMap_comp,
    kernel.lift_ι]

private def liftHigherRow (n : ℕ)
    (a : P.verticalRows.X (n + 1) ⟶ Q.verticalRows.X (n + 1))
    (ha : a ≫ Q.verticalRows.d (n + 1) n = 0) :
    P.verticalRows.X (n + 1) ⟶ Q.verticalRows.X (n + 2) := by
  letI : ∀ p : ℤ, Epi ((Q.successorRowToDifferentialKernel n).f p) := fun p => inferInstance
  letI : ∀ p : ℤ, Epi (cyclesMap (Q.successorRowToDifferentialKernel n) p) :=
    fun p => inferInstance
  exact P.liftRowMap (n + 1) (Q.successorRowToDifferentialKernel n)
    (kernel.lift (Q.verticalRows.d (n + 1) n) a ha)

private theorem liftHigherRow_comp (n : ℕ)
    (a : P.verticalRows.X (n + 1) ⟶ Q.verticalRows.X (n + 1))
    (ha : a ≫ Q.verticalRows.d (n + 1) n = 0) :
    liftHigherRow P Q n a ha ≫ Q.verticalRows.d (n + 2) (n + 1) = a := by
  letI : ∀ p : ℤ, Epi ((Q.successorRowToDifferentialKernel n).f p) := fun p => inferInstance
  letI : ∀ p : ℤ, Epi (cyclesMap (Q.successorRowToDifferentialKernel n) p) :=
    fun p => inferInstance
  change P.liftRowMap (n + 1) (Q.successorRowToDifferentialKernel n)
      (kernel.lift (Q.verticalRows.d (n + 1) n) a ha) ≫
        Q.verticalRows.d (n + 2) (n + 1) = a
  rw [← Q.successorRowToDifferentialKernel_ι n, ← Category.assoc, P.liftRowMap_comp,
    kernel.lift_ι]

variable (e : P.verticalRows ⟶ Q.verticalRows) (he : e.f 0 ≫ Q.aug = 0)

private def firstComparisonDefect : P.verticalRows.X 1 ⟶ Q.verticalRows.X 1 :=
  e.f 1 - P.verticalRows.d 1 0 ≫ liftFirstRow P Q e he

private theorem firstComparisonDefect_d :
    firstComparisonDefect P Q e he ≫ Q.verticalRows.d 1 0 = 0 := by
  rw [firstComparisonDefect, Preadditive.sub_comp, Category.assoc,
    liftFirstRow_comp, e.comm 1 0, sub_self]

private def liftSecondRow : P.verticalRows.X 1 ⟶ Q.verticalRows.X 2 :=
  liftHigherRow P Q 0 (firstComparisonDefect P Q e he) (firstComparisonDefect_d P Q e he)

private theorem liftSecondRow_comm :
    e.f 1 = P.verticalRows.d 1 0 ≫ liftFirstRow P Q e he +
      liftSecondRow P Q e he ≫ Q.verticalRows.d 2 1 := by
  have h := liftHigherRow_comp P Q 0 (firstComparisonDefect P Q e he)
    (firstComparisonDefect_d P Q e he)
  change liftSecondRow P Q e he ≫ Q.verticalRows.d 2 1 =
    e.f 1 - P.verticalRows.d 1 0 ≫ liftFirstRow P Q e he at h
  calc
    _ = (e.f 1 - P.verticalRows.d 1 0 ≫ liftFirstRow P Q e he) +
        P.verticalRows.d 1 0 ≫ liftFirstRow P Q e he := (sub_add_cancel _ _).symm
    _ = _ := by rw [← h, add_comm]

private def successorComparisonDefect (n : ℕ)
    (a : P.verticalRows.X (n + 1) ⟶ Q.verticalRows.X (n + 2)) :
    P.verticalRows.X (n + 2) ⟶ Q.verticalRows.X (n + 2) :=
  e.f (n + 2) - P.verticalRows.d (n + 2) (n + 1) ≫ a

private theorem successorComparisonDefect_d (n : ℕ)
    (a : P.verticalRows.X n ⟶ Q.verticalRows.X (n + 1))
    (a' : P.verticalRows.X (n + 1) ⟶ Q.verticalRows.X (n + 2))
    (h : e.f (n + 1) = P.verticalRows.d (n + 1) n ≫ a +
      a' ≫ Q.verticalRows.d (n + 2) (n + 1)) :
    successorComparisonDefect P Q e n a' ≫ Q.verticalRows.d (n + 2) (n + 1) = 0 := by
  rw [successorComparisonDefect, Preadditive.sub_comp, e.comm (n + 2) (n + 1), h,
    Preadditive.comp_add, ← Category.assoc, P.verticalRows.d_comp_d,
    zero_comp, zero_add, Category.assoc, sub_self]

private def liftSuccessorRow (n : ℕ)
    (a : P.verticalRows.X n ⟶ Q.verticalRows.X (n + 1))
    (a' : P.verticalRows.X (n + 1) ⟶ Q.verticalRows.X (n + 2))
    (h : e.f (n + 1) = P.verticalRows.d (n + 1) n ≫ a +
      a' ≫ Q.verticalRows.d (n + 2) (n + 1)) :
    P.verticalRows.X (n + 2) ⟶ Q.verticalRows.X (n + 3) :=
  liftHigherRow P Q (n + 1) (successorComparisonDefect P Q e n a')
    (successorComparisonDefect_d P Q e n a a' h)

private theorem liftSuccessorRow_comm (n : ℕ)
    (a : P.verticalRows.X n ⟶ Q.verticalRows.X (n + 1))
    (a' : P.verticalRows.X (n + 1) ⟶ Q.verticalRows.X (n + 2))
    (h : e.f (n + 1) = P.verticalRows.d (n + 1) n ≫ a +
      a' ≫ Q.verticalRows.d (n + 2) (n + 1)) :
    e.f (n + 2) = P.verticalRows.d (n + 2) (n + 1) ≫ a' +
      liftSuccessorRow P Q e n a a' h ≫ Q.verticalRows.d (n + 3) (n + 2) := by
  have hl := liftHigherRow_comp P Q (n + 1) (successorComparisonDefect P Q e n a')
    (successorComparisonDefect_d P Q e n a a' h)
  change liftSuccessorRow P Q e n a a' h ≫ Q.verticalRows.d (n + 3) (n + 2) =
    e.f (n + 2) - P.verticalRows.d (n + 2) (n + 1) ≫ a' at hl
  calc
    _ = (e.f (n + 2) - P.verticalRows.d (n + 2) (n + 1) ≫ a') +
        P.verticalRows.d (n + 2) (n + 1) ≫ a' := (sub_add_cancel _ _).symm
    _ = _ := by rw [← hl, add_comm]

/-- A vertical row map with zero original augmentation has a compatible
homotopy to zero by whole horizontal chain maps. -/
def verticalRowsNullHomotopy : Homotopy e 0 :=
  Homotopy.mkInductive e (liftFirstRow P Q e he) (liftFirstRow_comp P Q e he).symm
    (liftSecondRow P Q e he) (liftSecondRow_comm P Q e he)
    (fun n ⟨a, a', h⟩ =>
      ⟨liftSuccessorRow P Q e n a a' h, liftSuccessorRow_comm P Q e n a a' h⟩)

/-- Two actual maps of vertical row resolutions with the same original
augmentation are homotopic in the category of whole original-degree rows. -/
def verticalRowsHomotopyOfSameAugmentation
    (e₁ e₂ : P.verticalRows ⟶ Q.verticalRows)
    (h : e₁.f 0 ≫ Q.aug = e₂.f 0 ≫ Q.aug) : Homotopy e₁ e₂ :=
  Homotopy.equivSubZero.invFun (verticalRowsNullHomotopy P Q (e₁ - e₂) (by
    rw [HomologicalComplex.sub_f_apply, Preadditive.sub_comp, h, sub_self]))

end CategoryTheory.CartanEilenbergResolutionInt
