/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleQuotientNumbering
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic

/-!
The class of 0, 1, 2 and the singleton classes of 3 and 4 are numbered in two
orders related by a three-cycle. Each comparison is evaluated on a separately
supplied tuple with distinct nonzero coordinates.
-/
noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleQuotientNumberingTests

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev R := ZMod 27
private abbrev U := 𝟙_ Type
private abbrev D (n : ℕ) := higherInfinitesimalsTuple R 2 n
private def left : Fin 2 → Fin 5 := ![0, 1]
private def right : Fin 2 → Fin 5 := ![1, 2]
private def classes : Fin 5 → Fin 3 := ![0, 0, 0, 1, 2]
private def representatives : Fin 3 → Fin 5 := ![0, 3, 4]

private abbrev label := Function.Coequalizer.mk left right
private theorem labels_match : classes ∘ left = classes ∘ right := by
  funext i
  fin_cases i <;> rfl

private def numbered : Function.Coequalizer left right ≃ Fin 3 where
  toFun := Function.Coequalizer.desc left right classes labels_match
  invFun i := label (representatives i)
  left_inv x := by
    refine Quot.inductionOn x fun i ↦ ?_
    have h₀ : label 0 = label 1 := Function.Coequalizer.condition left right 0
    have h₁ : label 1 = label 2 := Function.Coequalizer.condition left right 1
    fin_cases i
    · rfl
    · exact h₀
    · exact h₀.trans h₁
    · rfl
    · rfl
  right_inv i := by fin_cases i <;> rfl

private abbrev fork := selectorCoequalizerFork R 2 left right numbered
private abbrev limiting := selectorCoequalizerForkIsLimit R 2 left right numbered

private def point {n : ℕ} (a : Fin n → R) (h : ∀ i j k, a i * a j * a k = 0) : U ⟶ D n :=
  lift R 2 n (fun i ↦ ↾fun _ ↦ a i) (fun w ↦ by
    rw [Fin.prod_univ_three]
    exact ConcreteCategory.ext_apply (fun _ ↦ h (w 0) (w 1) (w 2)))

private theorem point_read {n : ℕ} (a : Fin n → R) (h : ∀ i j k, a i * a j * a k = 0)
    (i : Fin n) : (point a h ≫ coord R 2 n i) PUnit.unit = a i :=
  ConcreteCategory.congr_hom (lift_coord R 2 n _ _ i) PUnit.unit

private def newClasses : Fin 5 → Fin 3 := ![1, 1, 1, 2, 0]
private def newRepresentatives : Fin 3 → Fin 5 := ![4, 0, 3]
private theorem newLabelsMatch : newClasses ∘ left = newClasses ∘ right := by
  funext i
  fin_cases i <;> rfl

private def newNumbered : Function.Coequalizer left right ≃ Fin 3 where
  toFun := Function.Coequalizer.desc left right newClasses newLabelsMatch
  invFun i := label (newRepresentatives i)
  left_inv x := by
    refine Quot.inductionOn x fun i ↦ ?_
    have h₀ : label 0 = label 1 := Function.Coequalizer.condition left right 0
    have h₁ : label 1 = label 2 := Function.Coequalizer.condition left right 1
    fin_cases i
    · rfl
    · exact h₀
    · exact h₀.trans h₁
    · rfl
    · rfl
  right_inv i := by fin_cases i <;> rfl

private abbrev newFork := selectorCoequalizerFork R 2 left right newNumbered
private abbrev newLimit := selectorCoequalizerForkIsLimit R 2 left right newNumbered
private abbrev comparison := IsLimit.conePointUniqueUpToIso limiting newLimit

private def oldValues : Fin 3 → R := ![3, 12, 6]
private def newValues : Fin 3 → R := ![12, 6, 15]
private theorem oldWords : ∀ i j k, oldValues i * oldValues j * oldValues k = 0 := by decide
private theorem newWords : ∀ i j k, newValues i * newValues j * newValues k = 0 := by decide
private abbrev oldPoint := point oldValues oldWords
private abbrev newPoint := point newValues newWords

private theorem read_comparison
    (old new : Function.Coequalizer left right ≃ Fin 3) (g : D 3 ⟶ D 3)
    (triangle : g ≫ (selectorCoequalizerFork R 2 left right new).ι =
      (selectorCoequalizerFork R 2 left right old).ι)
    (x : Fin 3 → R) (hx : ∀ i j k, x i * x j * x k = 0) (j : Fin 3) (a : Fin 5)
    (ha : new (label a) = j) :
    ((point x hx ≫ g) ≫ coord R 2 3 j) PUnit.unit = x (old (label a)) := by
  change g ≫ select R 2 (fun i ↦ new (label i)) =
    select R 2 (fun i ↦ old (label i)) at triangle
  have h := congrArg (fun f : D 3 ⟶ D 5 ↦ f ≫ coord R 2 5 a) triangle
  change (g ≫ select R 2 (fun i ↦ new (label i))) ≫ coord R 2 5 a =
    select R 2 (fun i ↦ old (label i)) ≫ coord R 2 5 a at h
  rw [Category.assoc, select_coord, select_coord, ha] at h
  rw [Category.assoc, h]
  exact point_read _ _ _

private theorem forward_read (j : Fin 3) :
    ((oldPoint ≫ comparison.hom) ≫ coord R 2 3 j) PUnit.unit =
      oldValues (classes (newRepresentatives j)) := by
  have h : comparison.hom ≫ newFork.ι = fork.ι :=
    IsLimit.conePointUniqueUpToIso_hom_comp limiting newLimit WalkingParallelPair.zero
  exact read_comparison numbered newNumbered comparison.hom h oldValues oldWords j
    (newRepresentatives j) (newNumbered.apply_symm_apply j)

private theorem inverse_read (j : Fin 3) :
    ((newPoint ≫ comparison.inv) ≫ coord R 2 3 j) PUnit.unit =
      newValues (newClasses (representatives j)) := by
  have h : comparison.inv ≫ fork.ι = newFork.ι :=
    IsLimit.conePointUniqueUpToIso_inv_comp limiting newLimit WalkingParallelPair.zero
  exact read_comparison newNumbered numbered comparison.inv h newValues newWords j
    (representatives j) (numbered.apply_symm_apply j)

/-- The two actual directions of the comparison give different cyclic orders. -/
example : (∀ i, ((oldPoint ≫ comparison.hom) ≫ coord R 2 3 i) PUnit.unit =
      (![6, 3, 12] : Fin 3 → R) i) ∧
    (∀ i, ((newPoint ≫ comparison.inv) ≫ coord R 2 3 i) PUnit.unit =
      (![6, 15, 12] : Fin 3 → R) i) := by
  constructor
  · intro i
    rw [forward_read]
    fin_cases i <;> rfl
  · intro i
    rw [inverse_read]
    fin_cases i <;> rfl

/-- Both mixed products survive and distinguish the two independently supplied inputs. -/
example : ((oldPoint ≫ comparison.hom) ≫ coord R 2 3 0) PUnit.unit *
      ((oldPoint ≫ comparison.hom) ≫ coord R 2 3 1) PUnit.unit = 18 ∧
    ((newPoint ≫ comparison.inv) ≫ coord R 2 3 0) PUnit.unit *
      ((newPoint ≫ comparison.inv) ≫ coord R 2 3 1) PUnit.unit = 9 := by
  rw [forward_read, forward_read, inverse_read, inverse_read]
  decide

private theorem triangle_read (z : U ⟶ D 3)
    (numbering : Function.Coequalizer left right ≃ Fin 3) (i : Fin 5)
    (v : R) (h : (z ≫ coord R 2 3 (numbering (label i))) PUnit.unit = v) :
    ((z ≫ (selectorCoequalizerFork R 2 left right numbering).ι) ≫
      coord R 2 5 i) PUnit.unit = v := by
  change ((z ≫ select R 2 (fun i ↦ numbering (label i))) ≫
    coord R 2 5 i) PUnit.unit = v
  rw [Category.assoc, select_coord]
  exact h

example : (((oldPoint ≫ comparison.hom) ≫ newFork.ι) ≫ coord R 2 5 3) PUnit.unit = 12 ∧
    (((newPoint ≫ comparison.inv) ≫ fork.ι) ≫ coord R 2 5 3) PUnit.unit = 15 := by
  constructor
  · apply triangle_read
    exact (forward_read (newNumbered (label 3))).trans (by decide)
  · apply triangle_read
    exact (inverse_read (numbered (label 3))).trans (by decide)

end HigherTupleQuotientNumberingTests
