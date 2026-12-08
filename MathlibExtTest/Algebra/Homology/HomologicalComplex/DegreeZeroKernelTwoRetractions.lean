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

/-!
# Two ambient retractions of one degree-zero kernel

For the differential `(x,y) ↦ (0,y)`, both `x` and `x + 2y` retract the inclusion
of the first coordinate. The homotopies compensate for the different projectors on
nonclosed elements, while the lifts through the common kernel agree on closed arrows.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace DegreeZeroKernelTwoRetractionsTest

private abbrev Scalar := ModuleCat.of ℤ ℤ
private abbrev Pair := ModuleCat.of ℤ (ℤ × ℤ)

private def embed : Scalar ⟶ Pair := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
private def retract (t : ℤ) : Pair ⟶ Scalar :=
  ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ + t • LinearMap.snd ℤ ℤ ℤ)
private def second : Pair ⟶ Pair := ModuleCat.ofHom
  ((LinearMap.inr ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ))

private def differentials (n : ℕ) : Pair ⟶ Pair := if n = 0 then second else 0

private theorem differentials_sq (n : ℕ) : differentials n ≫ differentials (n + 1) = 0 := by
  simp [differentials]

private abbrev K : CochainComplex (ModuleCat ℤ) ℕ :=
  CochainComplex.of (fun _ ↦ Pair) differentials differentials_sq

private theorem degreeZero_d : K.d 0 1 = second :=
  CochainComplex.of_d (fun _ ↦ Pair) differentials 0

private def shear (t : ℤ) : Pair ⟶ Pair := 𝟙 Pair - ModuleCat.ofHom
  ((t • LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ))

private def contraction (t : ℤ) (i j : ℕ) : K.X i ⟶ K.X j :=
  if i = 1 ∧ j = 0 then shear t else 0

private theorem contraction_zero (t : ℤ) (i j : ℕ) (h : ¬ (ComplexShape.up ℕ).Rel j i) :
    contraction t i j = 0 := by
  have h' : ¬ (i = 1 ∧ j = 0) := by
    rintro ⟨rfl, rfl⟩
    exact h (by decide)
  simp [contraction, h']

private def residual (t : ℤ) : K ⟶ K := 𝟙 K - Homotopy.nullHomotopicMap (contraction t)

private def contractionHomotopy (t : ℤ) : Homotopy (𝟙 K) (residual t) where
  hom := contraction t
  zero := contraction_zero t
  comm i := by
    change (𝟙 K : K ⟶ K).f i = dNext i (contraction t) + prevD i (contraction t) +
      (𝟙 K - Homotopy.nullHomotopicMap (contraction t)).f i
    rw [sub_f_apply]
    change _ = (dNext i (contraction t) + prevD i (contraction t)) +
      ((𝟙 K : K ⟶ K).f i - (dNext i (contraction t) + prevD i (contraction t)))
    rw [add_comm, sub_add_cancel]

private theorem no_incoming (s : ∀ i j, K.X i ⟶ K.X j) : prevD 0 s = 0 := by
  rw [prevD_nat]
  change s 0 0 ≫ K.d 0 0 = 0
  rw [K.shape 0 0 (by decide), comp_zero]

private theorem residual_zero (t : ℤ) : retract t ≫ embed = (residual t).f 0 := by
  change retract t ≫ embed = (𝟙 K - Homotopy.nullHomotopicMap (contraction t)).f 0
  rw [sub_f_apply, id_f]
  change retract t ≫ embed = 𝟙 Pair - (dNext 0 (contraction t) + prevD 0 (contraction t))
  rw [dNext_eq (contraction t) (show (ComplexShape.up ℕ).Rel 0 1 by decide),
    no_incoming, add_zero, degreeZero_d]
  simp only [contraction, and_self, ite_eq_left]
  apply ConcreteCategory.hom_ext
  intro x
  change (x.1 + t * x.2, 0) = (x.1 - (0 - t * x.2), x.2 - (x.2 - t * 0))
  simp

private theorem embed_split (t : ℤ) : embed ≫ retract t = 𝟙 Scalar := by
  apply ConcreteCategory.hom_ext
  intro x
  change x + t * 0 = x
  simp

private theorem embed_closed : embed ≫ K.d 0 1 = 0 := by rw [degreeZero_d]; rfl

private def sameForkLimit (t : ℤ) : IsLimit (KernelFork.ofι embed embed_closed) :=
  kernelIsLimitOfDegreeZeroHomotopy (contractionHomotopy t) embed (retract t)
    (embed_split t) (residual_zero t) embed_closed

private def fromLine : Scalar ⟶ Pair := ModuleCat.ofHom (5 • LinearMap.inl ℤ ℤ ℤ)
private def fromPlane : Pair ⟶ Pair :=
  ModuleCat.ofHom ((-2 : ℤ) • LinearMap.fst ℤ ℤ ℤ + (3 : ℤ) • LinearMap.snd ℤ ℤ ℤ) ≫ embed

private theorem fromLine_closed : fromLine ≫ K.d 0 1 = 0 := by rw [degreeZero_d]; rfl
private theorem fromPlane_closed : fromPlane ≫ K.d 0 1 = 0 := by rw [degreeZero_d]; rfl

private def lineLift (t : ℤ) : Scalar ⟶ Scalar :=
  (sameForkLimit t).lift (KernelFork.ofι fromLine fromLine_closed)
private def planeLift (t : ℤ) : Pair ⟶ Scalar :=
  (sameForkLimit t).lift (KernelFork.ofι fromPlane fromPlane_closed)

/-- The two literal limit lifts agree on the closed arrow from a line, and their
composites with the common inclusion recover its value. -/
example : lineLift 0 (-2) = -10 ∧ lineLift 2 (-2) = -10 ∧ fromLine (-2) = (-10, 0) ∧
    (lineLift 0 ≫ embed) (-2) = fromLine (-2) ∧ (lineLift 2 ≫ embed) (-2) = fromLine (-2) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A separately supplied closed arrow from a plane gives another nonzero reading
through both native lifts and the same inclusion. -/
example : planeLift 0 (4, 9) = 19 ∧ planeLift 2 (4, 9) = 19 ∧ fromPlane (4, 9) = (19, 0) ∧
    (planeLift 0 ≫ embed) (4, 9) = fromPlane (4, 9) ∧
    (planeLift 2 ≫ embed) (4, 9) = fromPlane (4, 9) := ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem degreeZero_equation (t : ℤ) :
    𝟙 Pair = K.d 0 1 ≫ (contractionHomotopy t).hom 1 0 + (residual t).f 0 := by
  have h := (contractionHomotopy t).comm 0
  rw [id_f, dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 by decide), no_incoming, add_zero] at h
  exact h

/-- Off the kernel the two evaluations differ. The outgoing term compensates for
exactly that difference in each native degree-zero homotopy equation. -/
example : K.d 0 1 (5, 7) = (0, 7) ∧ K.d 0 1 (5, 7) ≠ 0 ∧
    retract 0 (5, 7) = 5 ∧ retract 2 (5, 7) = 19 ∧
    (residual 0).f 0 (5, 7) = (5, 0) ∧ (residual 2).f 0 (5, 7) = (19, 0) ∧
    (K.d 0 1 ≫ (contractionHomotopy 0).hom 1 0) (5, 7) = (0, 7) ∧
    (K.d 0 1 ≫ (contractionHomotopy 2).hom 1 0) (5, 7) = (-14, 7) ∧
    (K.d 0 1 ≫ (contractionHomotopy 0).hom 1 0 + (residual 0).f 0) (5, 7) = (5, 7) ∧
    (K.d 0 1 ≫ (contractionHomotopy 2).hom 1 0 + (residual 2).f 0) (5, 7) = (5, 7) := by
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [degreeZero_d]; rfl
  · rw [degreeZero_d]; exact by decide
  · rw [← residual_zero]; rfl
  · rw [← residual_zero]; rfl
  · rw [degreeZero_d]; rfl
  · rw [degreeZero_d]; rfl
  · rw [← degreeZero_equation]; rfl
  · rw [← degreeZero_equation]; rfl

end DegreeZeroKernelTwoRetractionsTest
