/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nearly redundant travel-time recovery

For two fixed rays of the same phase with lengths `(1, 1)` and `(1, 1 + ε)`,
exact travel times uniquely recover the two positive cell slownesses: the
difference of the two times cancels the part common to both rays.

## i. Overview

`ε > 0` is the extra length of the second ray in cell 2; lengths, slownesses
and times are numerical real values in km, s/km and seconds. For exact times
`t = A *ᵥ s` with positive slownesses `s₁` and `s₂`, the recovered model is
`s₂ = (t₂ - t₁) / ε` and `s₁ = t₁ - s₂`. Changing only the second observation
by any real `δ` moves the recovered model by `(-δ / ε, δ / ε)`, and both
recovered components stay strictly positive exactly when
`-ε * s₂ < δ < ε * s₁`.

## ii. Key results

- `EarthScience.nearly_redundant_travel_time_recovery`: exact-time formulas,
  unique recovery, the perturbation shift and the strict positivity interval
  for the two rays above.

## iii. Table of contents

- A. Nearly redundant recovery

## iv. References

- KAUST, [Straight Ray Tomography Example](https://csim.kaust.edu.sa/files/SeismicInversion/Chapter.Tomo/lab.tomo1/lab1.html),
  Objective and Background; [Geophysics for Practicing Geoscientists, Travel times](https://gpg.geosci.xyz/content/seismic/traveltimes.html).
- Driscoll and Braun, [Fundamentals of Numerical Computation, §2.8](https://tobydriscoll.net/fnc-julia/linsys/condition-number.html),
  the fixed-matrix perturbation calculation preceding Definition 2.8.1.

## A. Nearly redundant recovery
-/

@[expose] public section

open scoped Matrix

namespace EarthScience

private theorem nearly_redundant_mulVec_zero (ε : ℝ) (r : Fin 2 → ℝ) :
    (Matrix.mulVec (!![1, 1; 1, 1 + ε] : Matrix (Fin 2) (Fin 2) ℝ) r) 0
      = r 0 + r 1 := by
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem nearly_redundant_mulVec_one (ε : ℝ) (r : Fin 2 → ℝ) :
    (Matrix.mulVec (!![1, 1; 1, 1 + ε] : Matrix (Fin 2) (Fin 2) ℝ) r) 1
      = r 0 + (1 + ε) * r 1 := by
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem nearly_redundant_comps_of_mulVec_eq (ε : ℝ) (q u : Fin 2 → ℝ)
    (h : Matrix.mulVec (!![1, 1; 1, 1 + ε] : Matrix (Fin 2) (Fin 2) ℝ) q
      = u) :
    q 0 + q 1 = u 0 ∧ q 0 + (1 + ε) * q 1 = u 1 := by
  have h0 := congrArg (fun v : Fin 2 → ℝ => v 0) h
  have h1 := congrArg (fun v : Fin 2 → ℝ => v 1) h
  rw [nearly_redundant_mulVec_zero] at h0
  rw [nearly_redundant_mulVec_one] at h1
  exact ⟨h0, h1⟩

private theorem nearly_redundant_sol_of_mulVec_eq (ε : ℝ) (hε : 0 < ε)
    (q u : Fin 2 → ℝ)
    (h : Matrix.mulVec (!![1, 1; 1, 1 + ε] : Matrix (Fin 2) (Fin 2) ℝ) q
      = u) :
    q 1 = (u 1 - u 0) / ε ∧ q 0 = u 0 - q 1 := by
  have hεne : ε ≠ 0 := ne_of_gt hε
  obtain ⟨h0, h1⟩ := nearly_redundant_comps_of_mulVec_eq ε q u h
  have hsub : ε * q 1 = u 1 - u 0 := by linarith [h0, h1]
  have hq1 : q 1 = (u 1 - u 0) / ε := by
    rw [eq_div_iff hεne]
    linarith [hsub]
  exact ⟨hq1, by linarith [h0]⟩

/-- Two fixed rays with lengths `(1, 1)` and `(1, 1 + ε)`, for `ε > 0`,
uniquely recover positive cell slownesses from exact travel times. For exact
times, the recovered second slowness is `(t₂ - t₁) / ε` and the first is `t₁`
minus the second. Changing only the second observation by any real `δ`
changes the recovered model by `(-δ / ε, δ / ε)`; both components remain
strictly positive exactly when `-ε * s₂ < δ < ε * s₁`. Lengths, slownesses,
and times are numerical real values in km, s/km, and seconds; the prescribed
rays have the same phase.

The sources give the travel-time model and the fixed-matrix perturbation
identity; they do not state the component formulas or the strict positivity
interval for these two rays.

Sources: KAUST, [Straight Ray Tomography Example](https://csim.kaust.edu.sa/files/SeismicInversion/Chapter.Tomo/lab.tomo1/lab1.html),
Objective and Background; [Geophysics for Practicing Geoscientists, Travel times](https://gpg.geosci.xyz/content/seismic/traveltimes.html);
Driscoll and Braun, [Fundamentals of Numerical Computation, §2.8](https://tobydriscoll.net/fnc-julia/linsys/condition-number.html),
the fixed-matrix perturbation calculation preceding Definition 2.8.1. -/
public theorem nearly_redundant_travel_time_recovery
    (s₁ s₂ ε : ℝ) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hε : 0 < ε) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1 + ε]
    let t := Matrix.mulVec A ![s₁, s₂]
    t 0 = s₁ + s₂ ∧
    t 1 = s₁ + (1 + ε) * s₂ ∧
    (∃ r : Fin 2 → ℝ,
      Matrix.mulVec A r = t ∧
      r 1 = (t 1 - t 0) / ε ∧
      r 0 = t 0 - r 1 ∧
      (∀ q : Fin 2 → ℝ, Matrix.mulVec A q = t → q = r)) ∧
    (∀ δ : ℝ, ∃ r : Fin 2 → ℝ,
      Matrix.mulVec A r = ![t 0, t 1 + δ] ∧
      (∀ q : Fin 2 → ℝ, Matrix.mulVec A q = ![t 0, t 1 + δ] → q = r) ∧
      r - ![s₁, s₂] = ![-δ / ε, δ / ε] ∧
      ((0 < r 0 ∧ 0 < r 1) ↔ -ε * s₂ < δ ∧ δ < ε * s₁))
    := by
  have _ := hs₁
  have _ := hs₂
  have hεne : ε ≠ 0 := ne_of_gt hε
  have ht0 : (Matrix.mulVec (!![1, 1; 1, 1 + ε] : Matrix (Fin 2) (Fin 2) ℝ)
      ![s₁, s₂]) 0 = s₁ + s₂ := by
    rw [nearly_redundant_mulVec_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have ht1 : (Matrix.mulVec (!![1, 1; 1, 1 + ε] : Matrix (Fin 2) (Fin 2) ℝ)
      ![s₁, s₂]) 1 = s₁ + (1 + ε) * s₂ := by
    rw [nearly_redundant_mulVec_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hdiff : (Matrix.mulVec (!![1, 1; 1, 1 + ε] : Matrix (Fin 2) (Fin 2) ℝ)
        ![s₁, s₂]) 1 -
      (Matrix.mulVec (!![1, 1; 1, 1 + ε] : Matrix (Fin 2) (Fin 2) ℝ)
        ![s₁, s₂]) 0 = ε * s₂ := by
    rw [ht0, ht1]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ht0
  · exact ht1
  · refine ⟨![s₁, s₂], rfl, ?_, ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [eq_div_iff hεne]
      linarith [hdiff]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [ht0]
      ring
    · intro q hq
      obtain ⟨hq1, hq0⟩ := nearly_redundant_sol_of_mulVec_eq ε hε q _ hq
      have hs₂ : s₂ = ((Matrix.mulVec (!![1, 1; 1, 1 + ε] :
          Matrix (Fin 2) (Fin 2) ℝ) ![s₁, s₂]) 1 -
          (Matrix.mulVec (!![1, 1; 1, 1 + ε] : Matrix (Fin 2) (Fin 2) ℝ)
            ![s₁, s₂]) 0) / ε := by
        rw [eq_div_iff hεne]
        linarith [hdiff]
      have e1 : q 1 = s₂ := by rw [hq1, ← hs₂]
      have e0 : q 0 = s₁ := by
        have hs₁' : s₁ = (Matrix.mulVec (!![1, 1; 1, 1 + ε] :
            Matrix (Fin 2) (Fin 2) ℝ) ![s₁, s₂]) 0 - s₂ := by
          rw [ht0]
          ring
        rw [hq0, e1, ← hs₁']
      ext i
      fin_cases i
      · simpa using e0
      · simpa using e1
  · intro δ
    refine ⟨![s₁ - δ / ε, s₂ + δ / ε], ?_, ?_, ?_, ?_⟩
    · ext i
      fin_cases i
      · simp only [Fin.mk_zero, nearly_redundant_mulVec_zero,
          nearly_redundant_mulVec_one, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        ring
      · simp only [Fin.mk_one, nearly_redundant_mulVec_zero,
          nearly_redundant_mulVec_one, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        field_simp
        ring
    · intro q hq
      obtain ⟨hq1, hq0⟩ := nearly_redundant_sol_of_mulVec_eq ε hε q _ hq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hq1 hq0
      have e1 : q 1 = s₂ + δ / ε := by
        have h1 : (Matrix.mulVec (!![1, 1; 1, 1 + ε] : Matrix (Fin 2) (Fin 2) ℝ)
              ![s₁, s₂]) 1 + δ -
            (Matrix.mulVec (!![1, 1; 1, 1 + ε] : Matrix (Fin 2) (Fin 2) ℝ)
              ![s₁, s₂]) 0 = ε * s₂ + δ := by
          linarith [hdiff]
        rw [hq1, h1]
        field_simp
      have e0 : q 0 = s₁ - δ / ε := by
        have hs₁' : s₁ - δ / ε = (Matrix.mulVec (!![1, 1; 1, 1 + ε] :
            Matrix (Fin 2) (Fin 2) ℝ) ![s₁, s₂]) 0 - (s₂ + δ / ε) := by
          rw [ht0]
          ring
        rw [hq0, e1, ← hs₁']
      ext i
      fin_cases i
      · simpa using e0
      · simpa using e1
    · ext i
      fin_cases i
      · simp only [Fin.mk_zero, Pi.sub_apply, Matrix.cons_val_zero]
        ring
      · simp only [Fin.mk_one, Pi.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · intro h
        obtain ⟨h0, h1⟩ := h
        have g0 : δ / ε < s₁ := by linarith [h0]
        have g1 : -s₂ < δ / ε := by linarith [h1]
        rw [div_lt_iff₀ hε] at g0
        rw [lt_div_iff₀ hε] at g1
        constructor <;> linarith [g0, g1]
      · intro h
        obtain ⟨h1, h0⟩ := h
        have g0 : δ / ε < s₁ := by
          rw [div_lt_iff₀ hε]
          linarith [h0]
        have g1 : -s₂ < δ / ε := by
          rw [lt_div_iff₀ hε]
          linarith [h1]
        constructor <;> linarith [g0, g1]

end EarthScience
