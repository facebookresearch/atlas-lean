/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.LyapunovAboveLevel
import Mathlib.Tactic

/-! # Tests for the Lyapunov criteria above a level

* The stopped process is Mathlib's `stoppedProcess` at a hitting time, and follows `V` while `Y`
  stays above the level.
* A process that does not move cannot tend to infinity: `measure_tendsto_atTop_eq_zero` with the
  Lyapunov process `max Y 0`.
* A process moving up by `1` at each step cannot stay in a strip:
  `measure_forall_mem_Ioo_eq_zero` with drift `1` and no noise.
-/

open MeasureTheory Filter Set MathlibExt.Probability.LyapunovAboveLevel

namespace MathlibExtTest.Probability.LyapunovAboveLevel

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

example (V Y : ℕ → Ω → ℝ) (s : ℝ) (T : ℕ) :
    stoppedFrom V Y s T =
      stoppedProcess (fun m => V (T + m)) (hittingAfter (fun j => Y (T + j)) (Iic s) 0) :=
  rfl

example (V Y : ℕ → Ω → ℝ) (s : ℝ) (T m : ℕ) (ω : Ω) (h : ∀ j, s < Y (T + j) ω) :
    stoppedFrom V Y s T m ω = V (T + m) ω :=
  stoppedFrom_eq_of_mem V Y s T m ω fun j _ => h j

example [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) {Y : ℕ → Ω → ℝ}
    (hY : StronglyAdapted ℱ Y) (hconst : ∀ n ω, Y (n + 1) ω = Y n ω) :
    μ {ω | Tendsto (fun n => Y n ω) atTop atTop} = 0 := by
  refine measure_tendsto_atTop_eq_zero ℱ (V := fun n ω => max (Y n ω) 0) (s := 0) hY
    (fun n => ((hY n).measurable.max measurable_const).stronglyMeasurable)
    (fun n ω => le_max_right _ _) (fun R => ⟨R, fun n ω h => h.trans (le_max_left _ _)⟩) ?_
  intro n B _ _ hint
  have e : (fun ω => max (Y (n + 1) ω) 0) = fun ω => max (Y n ω) 0 := by
    funext ω; rw [hconst]
  simp only [e]
  exact ⟨hint, le_rfl⟩

example [IsFiniteMeasure μ] (ℱ : Filtration ℕ m0) {Y : ℕ → Ω → ℝ}
    (hY : StronglyAdapted ℱ Y) (hY0 : ∀ n ω, 0 ≤ Y n ω) (hup : ∀ n ω, Y (n + 1) ω = Y n ω + 1)
    (a b : ℝ) (T : ℕ) : μ {ω | ∀ j, a < Y (T + j) ω ∧ Y (T + j) ω < b} = 0 :=
  measure_forall_mem_Ioo_eq_zero ℱ (D := fun _ _ => 1) (N := fun _ _ => 0) (K := 0) one_pos le_rfl
    hY hY0 (fun n ω => by simp [hup]) (fun _ _ _ _ => le_rfl) (fun _ => integrable_zero _ _ _)
    (fun _ _ _ => by simp) (fun _ _ _ _ => by simp) T

end MathlibExtTest.Probability.LyapunovAboveLevel
