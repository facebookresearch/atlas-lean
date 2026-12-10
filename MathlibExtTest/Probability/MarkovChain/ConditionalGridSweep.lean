/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Probability.MarkovChain.ConditionalGridSweep
import Mathlib.Tactic.NormNum

/-! Regression tests for sweep order, feasible conditioning, and the unnormalized trace. -/

open ProbabilityTheory.RectangularSweep

private abbrev square : Grid := ⟨2, by decide, fun _ => 1⟩

-- Flip the first bit, then flip the second bit only on the new first-bit-true line.
private def choices : Choices square := fun j l =>
  if hj : j = 0 then Equiv.swap (fun _ => false) (fun _ => true)
  else if l ⟨0, Ne.symm hj⟩ 0 then Equiv.swap (fun _ => false) (fun _ => true) else 1

private def start : Slot square := fun _ _ => false

example : boundary square choices 1 start 0 0 = true ∧
    boundary square choices 1 start 1 0 = false ∧
    boundary square choices 2 start 1 0 = true := by decide

example (H : Paths square 1) (hf : H.Feasible) : 0 < H.probability (1 / 2) :=
  H.probability_pos hf (by norm_num) (by norm_num)

-- With no marks every array is compatible, so the event has probability one.
private def noMarks (G : Grid) : Paths G 0 where
  path := fun i => Fin.elim0 i
  injectiveAt := fun _ _ => Fin.elim0 ‹Fin 0›
  offAxis := fun i => Fin.elim0 i

example (G : Grid) (z : ℝ) : (noMarks G).probability z = 1 := by
  classical
  have hall : ∀ ω : Choices G, (noMarks G).Compatible ω := fun _ i => Fin.elim0 i
  let e : {ω : Choices G // (noMarks G).Compatible ω} ≃ Choices G :=
    ⟨Subtype.val, fun ω => ⟨ω, hall ω⟩, fun _ => rfl, fun _ => rfl⟩
  exact (e.sum_comp (weight G z)).trans (sum_weight G z)

-- A reference completion cancels itself in the stabilizer, even with marks present.
example (H : Paths square 1) (hf : H.Feasible) :
    H.residual hf ⟨H.reference hf, hf.choose_spec⟩ = 1 := by
  apply Subtype.ext
  exact inv_mul_cancel _

-- On a one-slot axis the only permutation has mass one, including at the pure binary endpoint.
example : lineMass 0 1 (1 : Equiv.Perm (Word 0)) = 1 := by
  have hs := sum_lineMass 0 1
  simpa using hs

-- A constant identity representation on the event averages to the identity, not the event mass.
example (H : Paths square 1) (hf : H.Feasible) (z : ℝ) (hz : 0 ≤ z) (hz₁ : z < 1)
    (ρ : UnitaryIrrep H.stabilizer) (hρ : ∀ g, ρ.matrix g = 1) :
    H.conditionalAverage hf z ρ = 1 := by
  have hm : (H.probability z : ℂ) ≠ 0 := by
    exact_mod_cast (H.probability_pos hf hz hz₁).ne'
  simp only [Paths.conditionalAverage, hρ, ← Finset.sum_smul, ← Complex.ofReal_sum]
  change (H.probability z : ℂ)⁻¹ • (H.probability z : ℂ) • _ = _
  rw [smul_smul, inv_mul_cancel₀ hm, one_smul]

-- An identity matrix of size two has trace two, not one, for every moment order.
example (q : ℕ) : schattenMoment q (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
  simp [schattenMoment, Matrix.trace_one]

example : logMoment 0 = ⊥ := by simp [logMoment]
