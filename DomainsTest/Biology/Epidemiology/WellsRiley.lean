/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.WellsRiley
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Tests for the Wells–Riley equation

Non-vacuity witnesses with explicit numbers for every clause of `wells_riley_equation`: a room
that starts clean and relaxes to its steady state, the steady state itself, laws of the counts of
three susceptibles (fully dependent and independent), the unit dose, and the ventilation bound on
both sides of a target and with no infector.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open Domains.Biology.Epidemiology.WellsRiley

namespace DomainsTest.Biology.Epidemiology.WellsRiley

/-! ### The room: `V = 2`, `Q = 1`, one infector emitting `q = 3` -/

-- A room that starts clean, `C τ = 3 - 3 * exp (-(τ / 2))`, solves `V * C' = I * q - Q * C`.
private theorem clean_room_hasDerivAt (τ : ℝ) :
    HasDerivAt (fun τ : ℝ => 3 - 3 * Real.exp (-(τ / 2)))
      ((((1 : ℕ) : ℝ) * 3 - 1 * (3 - 3 * Real.exp (-(τ / 2)))) / 2) τ := by
  have h := ((((hasDerivAt_id' (x := τ)).div_const 2).fun_neg.exp).const_mul 3).const_sub 3
  convert h using 1
  push_cast
  ring

-- The clean room relaxes to the steady state `I * q / Q = 3` on the time scale `V / Q = 2`, and
-- is not at it: the clauses on solutions apply to a solution that is not constant.
example :
    (∀ τ : ℝ, 0 ≤ τ → 3 - 3 * Real.exp (-(τ / 2)) = 3 + (0 - 3) * Real.exp (-(τ / 2))) ∧
      Tendsto (fun τ : ℝ => 3 - 3 * Real.exp (-(τ / 2))) atTop (𝓝 3) := by
  have h := (wells_riley_equation (V := 2) (Q := 1) (q := 3) (p := 1) (t := 1) 1 two_pos one_pos
    three_pos one_pos one_pos).2.1 _ fun τ _ => clean_room_hasDerivAt τ
  simp only [Nat.cast_one, one_mul, div_one, neg_zero, zero_div, Real.exp_zero, mul_one,
    sub_self] at h
  exact ⟨h.1, h.2.1⟩

-- The constant `3` is the steady state of that room, and the constant `0` is not.
example :
    (∀ τ : ℝ, 0 ≤ τ → HasDerivAt (fun _ : ℝ => (3 : ℝ)) ((((1 : ℕ) : ℝ) * 3 - 1 * 3) / 2) τ) ∧
      ¬ ∀ τ : ℝ, 0 ≤ τ →
        HasDerivAt (fun _ : ℝ => (0 : ℝ)) ((((1 : ℕ) : ℝ) * 3 - 1 * 0) / 2) τ := by
  have h := (wells_riley_equation (V := 2) (Q := 1) (q := 3) (p := 1) (t := 1) 1 two_pos one_pos
    three_pos one_pos one_pos).1
  refine ⟨(h 3).2 (by norm_num), fun h0 => ?_⟩
  have := (h 0).1 h0
  norm_num at this

/-! ### Infection: `I = 2`, `q = 3`, `Q = 6`, `p = 1 / 2`, `t = 4`, so that `I * q / Q = 1` and
the dose is `I * q * p * t / Q = 2` -/

-- The constant steady state `1` solves the balance (with `V = 1`).
private theorem steady_hasDerivAt (τ : ℝ) (_ : 0 ≤ τ) :
    HasDerivAt (fun _ : ℝ => (1 : ℝ))
      ((((2 : ℕ) : ℝ) * 3 - 6 * (fun _ : ℝ => (1 : ℝ)) τ) / 1) τ := by
  have h : (((2 : ℕ) : ℝ) * 3 - 6 * (fun _ : ℝ => (1 : ℝ)) τ) / 1 = 0 := by norm_num
  rw [h]
  exact hasDerivAt_const τ 1

-- The dose over the exposure, as the Poisson mean, is `2`.
private theorem dose_toNNReal :
    (∫ τ in (0 : ℝ)..4, 1 / 2 * (fun _ : ℝ => (1 : ℝ)) τ).toNNReal = 2 := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  norm_num

-- The dose is `I * q * p * t / Q = 2`.
example : ∫ τ in (0 : ℝ)..4, 1 / 2 * (fun _ : ℝ => (1 : ℝ)) τ = 2 := by
  have h := ((wells_riley_equation (V := 1) (Q := 6) (q := 3) (p := 1 / 2) (t := 4) 2 one_pos
    (by norm_num) three_pos (by norm_num) (by norm_num)).2.1 _ steady_hasDerivAt).2.2
    (by norm_num)
  rw [h.1]
  norm_num

-- Three susceptibles who all inhale the same `Po(2)` count, a fully dependent law: the expected
-- number of new cases is still `3 * (1 - exp (-2))`.
example :
    ∫ N, (#{i | 1 ≤ N i} : ℝ) ∂((poissonMeasure 2).map fun n (_ : Fin 3) => n) =
      3 * (1 - Real.exp (-2)) := by
  have hdiag : Measurable fun (n : ℕ) (_ : Fin 3) => n := Measurable.of_discrete
  have hlaw : ∀ i : Fin 3, HasLaw (fun N : Fin 3 → ℕ => N i)
      (poissonMeasure (∫ τ in (0 : ℝ)..4, 1 / 2 * (fun _ : ℝ => (1 : ℝ)) τ).toNNReal)
      ((poissonMeasure 2).map fun n (_ : Fin 3) => n) := fun i => by
    rw [dose_toNNReal]
    refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
    rw [Measure.map_map (measurable_pi_apply i) hdiag]
    exact Measure.map_id
  have h := ((wells_riley_equation (V := 1) (Q := 6) (q := 3) (p := 1 / 2) (t := 4) 2 one_pos
    (by norm_num) three_pos (by norm_num) (by norm_num)).2.1 _ steady_hasDerivAt).2.2
    (by norm_num)
  rw [(h.2 _ hlaw).2.2]
  norm_num

-- Three independent susceptibles, the coordinates of `Po(2)³`: each inhales two quanta on
-- average and is infected with probability `1 - exp (-2)`.
example :
    (∀ i : Fin 3, ∫ N, (N i : ℝ) ∂(Measure.pi fun _ : Fin 3 => poissonMeasure 2) = 2) ∧
      (∀ i : Fin 3, (Measure.pi fun _ : Fin 3 => poissonMeasure 2).real {N | 1 ≤ N i} =
        1 - Real.exp (-2)) ∧
      ∫ N, (#{i | 1 ≤ N i} : ℝ) ∂(Measure.pi fun _ : Fin 3 => poissonMeasure 2) =
        3 * (1 - Real.exp (-2)) := by
  have hlaw : ∀ i : Fin 3, HasLaw (fun N : Fin 3 → ℕ => N i)
      (poissonMeasure (∫ τ in (0 : ℝ)..4, 1 / 2 * (fun _ : ℝ => (1 : ℝ)) τ).toNNReal)
      (Measure.pi fun _ : Fin 3 => poissonMeasure 2) := fun i => by
    rw [dose_toNNReal]
    exact (measurePreserving_eval (fun _ : Fin 3 => poissonMeasure 2) i).hasLaw
  have h := ((wells_riley_equation (V := 1) (Q := 6) (q := 3) (p := 1 / 2) (t := 4) 2 one_pos
    (by norm_num) three_pos (by norm_num) (by norm_num)).2.1 _ steady_hasDerivAt).2.2
    (by norm_num)
  obtain ⟨hmean, hprob, hcases⟩ := h.2 _ hlaw
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · rw [hmean i]
    norm_num
  · rw [hprob i]
    norm_num
  · rw [hcases]
    norm_num

/-! ### The quantum -/

-- One quantum on average infects with probability `1 - exp (-1)`.
example : (poissonMeasure 1).real {n | 1 ≤ n} = 1 - Real.exp (-1) :=
  (wells_riley_equation (V := 1) (Q := 1) (q := 1) (p := 1) (t := 1) 0 one_pos one_pos one_pos
    one_pos one_pos).2.2.1

/-! ### Ventilation -/

-- With `I * q * p * t = 12` and the target `P* = 1 - exp (-1)`, the bound is `Q ≥ 12`: `Q = 12`
-- meets the target and `Q = 6` does not.
example :
    1 - Real.exp (-(((2 : ℕ) : ℝ) * 3 * (1 / 2) * 4 / 12)) ≤ 1 - Real.exp (-1) ∧
      ¬ 1 - Real.exp (-(((2 : ℕ) : ℝ) * 3 * (1 / 2) * 4 / 6)) ≤ 1 - Real.exp (-1) := by
  have hP0 : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)
    linarith
  have hP1 : 1 - Real.exp (-1) < 1 := by linarith [Real.exp_pos (-1)]
  have hL : -Real.log (1 - (1 - Real.exp (-1))) = 1 := by
    rw [sub_sub_cancel, Real.log_exp, neg_neg]
  have h12 := (wells_riley_equation (V := 1) (Q := 12) (q := 3) (p := 1 / 2) (t := 4) 2 one_pos
    (by norm_num) three_pos (by norm_num) (by norm_num)).2.2.2 _ hP0 hP1
  have h6 := (wells_riley_equation (V := 1) (Q := 6) (q := 3) (p := 1 / 2) (t := 4) 2 one_pos
    (by norm_num) three_pos (by norm_num) (by norm_num)).2.2.2 _ hP0 hP1
  rw [hL] at h12 h6
  refine ⟨h12.2 (by norm_num), fun h => ?_⟩
  have := h6.1 h
  norm_num at this

-- With no infector the bound is `Q ≥ 0`: every ventilation rate meets every target.
example (Q Pstar : ℝ) (hQ : 0 < Q) (h0 : 0 < Pstar) (h1 : Pstar < 1) :
    1 - Real.exp (-(((0 : ℕ) : ℝ) * 3 * 1 * 1 / Q)) ≤ Pstar :=
  ((wells_riley_equation (V := 1) (q := 3) (p := 1) (t := 1) 0 one_pos hQ three_pos one_pos
    one_pos).2.2.2 Pstar h0 h1).2 (by simpa using hQ.le)

end DomainsTest.Biology.Epidemiology.WellsRiley
