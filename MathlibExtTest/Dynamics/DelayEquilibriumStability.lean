/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.DelayEquilibriumStability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tests for the stability notions of delay equations

Three solution relations on real paths: the zero path alone (`0` is locally asymptotically
stable), the constant paths (`0` is Lyapunov stable but not locally attracting, so the two parts
of local asymptotic stability are independent), and the paths `t ↦ c e^t` (`0` is not Lyapunov
stable, by `not_isLyapunovStable_of_escape`).
-/

@[expose] public section

open Filter Real
open scoped Topology
open MathlibExt.Dynamics.DelayEquilibriumStability

namespace MathlibExtTest.Dynamics.DelayEquilibriumStability

/-- Only the zero path is a solution: `0` is locally asymptotically stable. -/
example : IsLocallyAsymptoticallyStable (fun x : ℝ → ℝ => x = fun _ => 0) 0 := by
  refine ⟨fun ε hε => ⟨1, one_pos, ?_⟩, ⟨1, one_pos, ?_⟩⟩
  · rintro x rfl - t -
    simpa using hε
  · rintro x rfl -
    exact tendsto_const_nhds

/-- The constant paths: `0` is Lyapunov stable. -/
example : IsLyapunovStable (fun x : ℝ → ℝ => ∃ c, x = fun _ => c) 0 := by
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  rintro x ⟨c, rfl⟩ hhist t -
  exact hhist 0 le_rfl

/-- The constant paths: `0` is not locally attracting, since the constant path `δ / 2` stays at
distance `δ / 2`. -/
example : ¬ IsLocallyAttracting (fun x : ℝ → ℝ => ∃ c, x = fun _ => c) 0 := by
  rintro ⟨δ, hδ, h⟩
  have hlim := h (fun _ => δ / 2) ⟨δ / 2, rfl⟩ (fun s _ => by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  have : δ / 2 = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  linarith

/-- The constant paths: `0` is therefore not locally asymptotically stable. -/
example : ¬ IsLocallyAsymptoticallyStable (fun x : ℝ → ℝ => ∃ c, x = fun _ => c) 0 := by
  rintro ⟨-, ⟨δ, hδ, h⟩⟩
  have hlim := h (fun _ => δ / 2) ⟨δ / 2, rfl⟩ (fun s _ => by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  have : δ / 2 = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  linarith

/-- The paths `t ↦ c e^t`: their history on `(-∞, 0]` is within `|c|` of `0`, but they reach
distance `1` from `0`, so `0` is not Lyapunov stable. -/
example : ¬ IsLyapunovStable (fun x : ℝ → ℝ => ∃ c, x = fun t => c * exp t) 0 := by
  refine not_isLyapunovStable_of_escape one_pos fun δ hδ => ?_
  refine ⟨fun t => δ / 2 * exp t, ⟨δ / 2, rfl⟩, fun s hs => ?_,
    ⟨max 0 (log (2 / δ)), le_max_left _ _, ?_⟩⟩
  · rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have : exp s ≤ 1 := exp_le_one_iff.2 hs
    nlinarith
  · rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have h1 : 2 / δ ≤ exp (max 0 (log (2 / δ))) := by
      calc 2 / δ = exp (log (2 / δ)) := (exp_log (by positivity)).symm
        _ ≤ exp (max 0 (log (2 / δ))) := exp_le_exp.2 (le_max_right _ _)
    have h2 : δ / 2 * (2 / δ) = 1 := by field_simp
    calc (1 : ℝ) = δ / 2 * (2 / δ) := h2.symm
      _ ≤ δ / 2 * exp (max 0 (log (2 / δ))) := by gcongr

/-- Fewer solutions keep local asymptotic stability. -/
example {Sol Sol' : (ℝ → ℝ) → Prop} {a : ℝ} (h : IsLocallyAsymptoticallyStable Sol a)
    (hSol : ∀ x, Sol' x → Sol x) : IsLocallyAsymptoticallyStable Sol' a :=
  h.mono hSol

end MathlibExtTest.Dynamics.DelayEquilibriumStability
