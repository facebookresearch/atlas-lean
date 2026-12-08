/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Prod
import MathlibExt.Algebra.Homology.HomologicalComplex.DegreeZeroKernel

/-! The first differential on a pair projects onto the second coordinate. Its kernel
inserts the first coordinate, and the lift of a closed arrow reads that coordinate. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace DegreeZeroKernelTests

private abbrev scalar := ModuleCat.of ℤ ℤ
private abbrev pair := ModuleCat.of ℤ (ℤ × ℤ)

private def embed : scalar ⟶ pair := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
private def evaluate : pair ⟶ scalar := ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)
private def second : pair ⟶ pair := ModuleCat.ofHom
  ((LinearMap.inr ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ))

private def differentials (n : ℕ) : pair ⟶ pair := if n = 0 then second else 0

private theorem differentials_sq (n : ℕ) : differentials n ≫ differentials (n + 1) = 0 := by
  simp [differentials]

private abbrev K : CochainComplex (ModuleCat ℤ) ℕ :=
  CochainComplex.of (fun _ ↦ pair) differentials differentials_sq

private def contraction (i j : ℕ) : K.X i ⟶ K.X j :=
  if i = 1 ∧ j = 0 then 𝟙 pair else 0

private theorem contraction_zero (i j : ℕ) (h : ¬ (ComplexShape.up ℕ).Rel j i) :
    contraction i j = 0 := by
  have h' : ¬ (i = 1 ∧ j = 0) := by
    rintro ⟨rfl, rfl⟩
    exact h (by decide)
  simp [contraction, h']

private def residual : K ⟶ K := 𝟙 K - Homotopy.nullHomotopicMap contraction

private def contractionHomotopy : Homotopy (𝟙 K) residual :=
  Homotopy.equivSubZero.symm (by
    change Homotopy (𝟙 K - (𝟙 K - Homotopy.nullHomotopicMap contraction)) 0
    rw [sub_sub_cancel]
    exact Homotopy.nullHomotopy contraction contraction_zero)

private theorem degreeZero_d : K.d 0 1 = second := by
  exact CochainComplex.of_d (fun _ ↦ pair) differentials 0

private theorem residual_zero : evaluate ≫ embed = residual.f 0 := by
  have out := dNext_eq contraction (show (ComplexShape.up ℕ).Rel 0 1 by decide)
  have incoming : prevD 0 contraction = 0 := by
    rw [prevD_nat]
    change contraction 0 0 ≫ K.d 0 0 = 0
    simp [contraction]
  change evaluate ≫ embed = (𝟙 K - Homotopy.nullHomotopicMap contraction).f 0
  rw [sub_f_apply, id_f]
  change evaluate ≫ embed = 𝟙 pair - (dNext 0 contraction + prevD 0 contraction)
  rw [out, incoming, add_zero, degreeZero_d]
  simp only [contraction, and_self, ite_eq_left, Category.comp_id]
  apply ConcreteCategory.hom_ext
  intro x
  change (x.1, 0) = (x.1 - 0, x.2 - x.2)
  simp

private theorem embed_closed : embed ≫ K.d 0 1 = 0 := by
  rw [degreeZero_d]
  rfl

private def kernelLimit :=
  kernelIsLimitOfDegreeZeroHomotopy contractionHomotopy embed evaluate rfl
    residual_zero embed_closed

private def closedArrow : scalar ⟶ pair := ModuleCat.ofHom (3 • LinearMap.inl ℤ ℤ ℤ)

private theorem closedArrow_closed : closedArrow ≫ K.d 0 1 = 0 := by
  rw [degreeZero_d]
  rfl

private abbrev sample := KernelFork.ofι closedArrow closedArrow_closed

private def liftedArrow : scalar ⟶ scalar := kernelLimit.lift sample

example : liftedArrow 2 = 6 := rfl

example : (closedArrow ≫ evaluate) 2 = 6 := rfl

example : (liftedArrow ≫ embed) 2 = (6, 0) := rfl

example : closedArrow 2 = (6, 0) := rfl

example : K.d 0 1 (5, 7) = (0, 7) := by
  rw [degreeZero_d]
  rfl

private theorem readResidualOne : residual.f 1 (5, 7) = (5, 0) := by
  have outgoing : K.d 1 2 = 0 := CochainComplex.of_d (fun _ ↦ pair) differentials 1
  simp only [residual, sub_f_apply, id_f]
  change (𝟙 pair - (dNext 1 contraction + prevD 1 contraction)) (5, 7) = (5, 0)
  rw [dNext_eq contraction (show (ComplexShape.up ℕ).Rel 1 2 by decide),
    prevD_eq contraction (show (ComplexShape.up ℕ).Rel 0 1 by decide),
    outgoing, zero_comp, zero_add, degreeZero_d]
  simp only [contraction, and_self, ite_eq_left, Category.id_comp]
  rfl

/-- The specified split kernel and lift coexist with a nonzero positive-degree residual. -/
example : liftedArrow (-3) = -9 ∧ (liftedArrow ≫ embed) (-3) = (-9, 0) ∧
    closedArrow (-3) = (-9, 0) ∧ residual.f 1 (5, 7) = (5, 0) ∧
    ¬ ∀ n : ℕ, residual.f (n + 1) = 0 := by
  refine ⟨rfl, rfl, rfl, readResidualOne, ?_⟩
  intro vanish
  have eq := ConcreteCategory.congr_hom (show residual.f 1 = 0 from vanish 0) ((5, 7) : ℤ × ℤ)
  rw [readResidualOne] at eq
  exact (by decide : ((5, 0) : ℤ × ℤ) ≠ (0, 0)) eq

end DegreeZeroKernelTests
