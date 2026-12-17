/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ChenSteinZeroOccurrence
import Mathlib.Tactic.NormNum

/-! # The zero-event approximation for one indicator and for finite dependence error -/

namespace MathlibExtTest.ChenSteinZeroOccurrence

open MeasureTheory ProbabilityTheory.ChenStein
open WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

-- For one certain event, the Poisson prediction of no occurrences is exp(-1), while
-- the true probability is zero. Only the self-neighbor contribution b₁ survives.
example : ENNReal.ofReal (Real.exp (-1)) ≤ ENNReal.ofReal (1 - Real.exp (-1)) ∧
    ENNReal.ofReal (1 - Real.exp (-1)) < 1 := by
  let X (_ : Unit) (_ : Ω) := 1
  let B (_ : Unit) : Set Unit := Set.univ
  have hx : BernoulliSetting P X B :=
    ⟨inferInstance, fun _ => measurable_const, fun _ _ => le_rfl, by simp [X], by simp [X],
      fun a => Set.mem_univ a⟩
  have prob (a : Unit) : pr P X a = 1 := by simp [pr, X]
  have intensity : lam P X = 1 := by simp [lam, prob]
  have w (ω) : W X ω = 1 := by simp [W, X]
  have first : b₁ P X B = 1 := by simp [b₁, prob, B]
  have second : b₂ P X B = 0 := by
    have empty (a : Unit) : B a \ {a} = ∅ := by ext b; simp [B]
    simp [b₂, empty]
  have third : b₃ P X B = 0 := by simp [b₃, X, prob]
  have third' : b₃' P X B = 0 := by simp [b₃', X, prob]
  obtain ⟨bound, strict⟩ := abs_prob_W_eq_zero_sub_exp_le P X B hx
  simp only [first, second, third, third', intensity, w] at bound strict
  simpa using And.intro bound strict

-- Two copies of the same Bernoulli variable have a genuine pair contribution:
-- each index sees the other, so b₂ is twice the success probability, not its square.
example (Y : Ω → ℕ) (hY : ∀ ω, Y ω ≤ 1) :
    let X (_ : Fin 2) := Y
    let B (_ : Fin 2) : Set (Fin 2) := Set.univ
    b₂ P X B = 2 * ∫⁻ ω, (Y ω : ℝ≥0∞) ∂P := by
  classical
  intro X B
  have pair (ω) : (Y ω : ℝ≥0∞) * Y ω = Y ω := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hY ω) with e | e <;> simp [e]
  have other (a : Fin 2) : B a \ {a} = {1 - a} := by
    ext b; fin_cases a <;> fin_cases b <;> decide
  have term (i : Fin 2) : (∑' j : (B i \ {i} : Set (Fin 2)),
      ∫⁻ ω, (X i ω : ℝ≥0∞) * X j ω ∂P) = ∫⁻ ω, (Y ω : ℝ≥0∞) ∂P := by
    rw [_root_.tsum_subtype (B i \ {i}) (fun j => ∫⁻ ω, (X i ω : ℝ≥0∞) * X j ω ∂P), other]
    simp [X, pair]
  rw [b₂, tsum_congr term]; simp [two_mul]

-- Countably many indicators need not have a finite pair error. The unconditional
-- inequality is still present, even without discharging the strict comparison's premise.
example {I : Type*} [Countable I] (X : I → Ω → ℕ) (B : I → Set I) (hX : BernoulliSetting P X B) :
    ENNReal.ofReal |P.real {ω | W X ω = 0} - Real.exp (-lam P X)| ≤
      (b₁ P X B + b₂ P X B + b₃' P X B) * ENNReal.ofReal ((1 - Real.exp (-lam P X)) / lam P X) :=
  (abs_prob_W_eq_zero_sub_exp_le P X B hX).1

end MathlibExtTest.ChenSteinZeroOccurrence
