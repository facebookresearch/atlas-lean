/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.ConceptGeometry
import Mathlib.Algebra.Order.Star.Real

open MeasureTheory Cslib.MachineLearning.ConceptGeometry
open scoped Matrix

private def first : Concept (Bool × Bool) := fun y => some y.1
private def second : Concept (Bool × Bool) := fun y => some y.2

example : IsCausallySeparable first second (fun w z => some (w, z)) :=
  ⟨Prod.mk, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩

-- A complete table with the two intervention labels swapped is not a valid witness.
example : ¬ IsCausallySeparable first second (fun w z => some (z, w)) := by
  rintro ⟨out, hout, hvalid⟩
  have htoken := Option.some.inj (hout false true)
  have hlabel := (hvalid false true).1
  rw [← htoken] at hlabel
  cases hlabel

-- Missing a counterfactual cannot be repaired just by finding a token with the right labels.
example : ¬ IsCausallySeparable first second
    (fun w z => if w && z then none else some (w, z)) := by
  rintro ⟨out, hout, _⟩
  have h := hout true true
  simp at h

-- An actual separable pair with the same nonzero direction rules out the identity metric.
example (γ : (Bool × Bool) → Fin 1 → ℝ)
    (pairs : Concept (Bool × Bool) → ProbabilityMeasure ((Bool × Bool) × (Bool × Bool)))
    (joint : Concept (Bool × Bool) → Concept (Bool × Bool) → Bool → Bool → Option (Bool × Bool))
    (hSep : IsCausallySeparable first second (joint first second))
    (hFirst : IsUnembeddingDirection γ first (pairs first) 1)
    (hSecond : IsUnembeddingDirection γ second (pairs second) 1) :
    ¬ IsCausalInnerProduct γ pairs joint 1 := by
  intro h
  have hOrth := h.2 first second 1 1 hSep hFirst hSecond
  simp [Matrix.one_mulVec, dotProduct] at hOrth

private def binaryVectors (y : Bool) : Fin 1 → ℝ := fun _ => if y then 1 else -1

private noncomputable def pairLaw : ProbabilityMeasure (Bool × Bool) :=
  ⟨Measure.dirac (false, true), inferInstance⟩

example : IsUnembeddingDirection binaryVectors some pairLaw 1 := by
  refine ⟨by intro h; simpa using congrFun h 0, ?_⟩
  change ∀ᵐ y ∂Measure.dirac (false, true),
    some y.1 = some false ∧ some y.2 = some true ∧
      ∃ a : ℝ, 0 < a ∧ binaryVectors y.2 - binaryVectors y.1 = a • (1 : Fin 1 → ℝ)
  rw [ae_dirac_eq, Filter.eventually_pure]
  refine ⟨rfl, rfl, 2, by norm_num, ?_⟩
  ext i
  norm_num [binaryVectors, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

-- Strictly positive scaling does not allow the direction to be flipped.
example : ¬ IsUnembeddingDirection binaryVectors some pairLaw (-1) := by
  rintro ⟨_, h⟩
  change ∀ᵐ y ∂Measure.dirac (false, true), _ at h
  rw [ae_dirac_eq, Filter.eventually_pure] at h
  obtain ⟨_, _, a, ha, hvec⟩ := h
  have h0 := congrFun hvec 0
  norm_num [binaryVectors, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h0
  linarith

private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℝ

example (x : Fin 1 → ℝ) : 0 < labelMass binaryVectors some x true :=
  labelMass_pos binaryVectors some x (y := true) rfl

example : ∀ i j : Fin 2, i ≠ j →
    ((1 : Mat₂)ᵀ * (Matrix.diagonal (fun k : Fin 2 => (k.val : ℝ) + 2))⁻¹ * (1 : Mat₂)) i j
      = 0 := by
  let v := fun k : Fin 2 => (k.val : ℝ) + 2
  have hCov : (Matrix.diagonal v).PosDef := Matrix.PosDef.diagonal (fun k => by
    dsimp [v]
    positivity)
  have h := whitening_basis (1 : Mat₂) 1 (Matrix.diagonal v) v
    (by simp) hCov (by simp) (by simp)
  intro i j hij
  change ((1 : Mat₂)ᵀ * (Matrix.diagonal v)⁻¹ * (1 : Mat₂)) i j = 0
  rw [h.2.2.2, Matrix.diagonal_apply_ne _ hij]
