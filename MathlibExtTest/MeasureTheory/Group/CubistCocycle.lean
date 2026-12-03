/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Group.CubistCocycle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

open MeasureTheory CubistCocycle

/-! The operator in one, two and three variables. -/

example {G : Type*} [AddCommGroup G] (φ : G → ℝ) (x : G) : diff 1 φ ![x] = φ x :=
  diff_one φ ![x]

example {G : Type*} [AddCommGroup G] (φ : G → ℝ) (x y : G) :
    diff 2 φ ![x, y] = φ (x + y) - φ x - φ y := by
  change diff (0 + 1 + 1) φ (Fin.cons x (Fin.cons y Fin.elim0)) = _
  rw [diff_cons_cons, diff_one, diff_one, diff_one]
  rfl

example {G : Type*} [AddCommGroup G] (φ : G → ℝ) (x y z : G) :
    diff 3 φ ![x, y, z] = φ (x + y + z) - φ (x + y) - φ (x + z) - φ (y + z) + φ x + φ y + φ z := by
  change diff (1 + 1 + 1) φ (Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0))) = _
  rw [diff_cons_cons]
  change diff (0 + 1 + 1) φ (Fin.cons (x + y) (Fin.cons z Fin.elim0)) -
    diff (0 + 1 + 1) φ (Fin.cons x (Fin.cons z Fin.elim0)) -
    diff (0 + 1 + 1) φ (Fin.cons y (Fin.cons z Fin.elim0)) = _
  have h1 : ∀ w : G, diff (0 + 1) φ (Fin.cons w Fin.elim0) = φ w := fun w => diff_one φ _
  simp only [diff_cons_cons, h1]
  ring

/-! The lemma on the circle `ℝ / ℤ`, with its Haar measure of total mass `1`. -/

instance : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
  ⟨by simp [AddCircle.measure_univ]⟩

/-- Moret-Bailly's case `n = 2`: a continuous `2`-cocycle on the circle is `𝒟₂` of exactly one
continuous function. -/
example (ψ : (Fin 2 → AddCircle (1 : ℝ)) → ℝ) (hψ : Continuous ψ) (hc : IsPairwiseCocycle ψ) :
    ∃! φ : AddCircle (1 : ℝ) → ℝ, Continuous φ ∧ ψ = diff 2 φ :=
  existsUnique_continuous_eq_diff volume 1 hψ hc

/-- The formula in the case `n = 2`: `φ x = -∫ ψ (x, u) du`. -/
example (ψ : (Fin 2 → AddCircle (1 : ℝ)) → ℝ) (hψ : Continuous ψ) (hc : IsPairwiseCocycle ψ) :
    ψ = diff 2 fun x => (-1) ^ 1 * iteratedIntegral volume 1 fun u => ψ (Fin.cons x u) :=
  ((continuous_and_eq_diff_iff volume 1 hψ hc _).2 rfl).2

/-- With one variable the hypothesis is empty and `φ = ψ`. -/
example (ψ : (Fin 1 → AddCircle (1 : ℝ)) → ℝ) (hψ : Continuous ψ) (φ : AddCircle (1 : ℝ) → ℝ) :
    Continuous φ ∧ ψ = diff 1 φ ↔
      φ = fun x => (-1) ^ 0 * iteratedIntegral volume 0 fun u => ψ (Fin.cons x u) :=
  continuous_and_eq_diff_iff volume 0 hψ (fun i j hij => absurd hij (by omega)) φ

/-! Uniqueness: a continuous pointed map of degree `1` on the circle is zero. -/

example (ρ : AddCircle (1 : ℝ) → ℝ) (hρ : Continuous ρ) (h : diff 2 ρ = 0) : ρ = 0 :=
  eq_zero_of_diff_eq_zero 1 ρ hρ h

/-! Compactness cannot be dropped: on `ℝ` the identity is continuous, nonzero, and
`𝒟₂(id) = 0`. -/

example : diff 2 (id : ℝ → ℝ) = 0 ∧ (id : ℝ → ℝ) ≠ 0 := by
  refine ⟨funext fun x => ?_, fun h => by simpa using congrFun h 1⟩
  rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail (Fin.tail x)]
  change diff (0 + 1 + 1) id _ = 0
  rw [diff_cons_cons, diff_one, diff_one, diff_one]
  simp
