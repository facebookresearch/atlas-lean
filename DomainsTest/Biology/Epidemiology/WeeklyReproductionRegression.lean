/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.WeeklyReproductionRegression
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Tests for the multiplicative regression model of the weekly effective reproduction number

Witnesses for the declarations of `Domains.Biology.Epidemiology.WeeklyReproductionRegression`:

* a calendar of consecutive seasons of `33` weeks (week 40 through week 20 of the following year),
  in which every week is in season, with `weekInSeason 33 = 1` and `weekInSeason 65 = 33`;
* the cumulative incidence at the first week of a season is the incidence of that week;
* the monomial basis `1, w, w², w³` is a cubic-spline basis on any knots, and the parameters with
  `b = (0, 0, 0, 0)` are admissible;
* with `β = 0` and `b = 0` the model is the baseline `exp α`.
-/

open Domains.Biology.Epidemiology.WeeklyReproductionRegression

namespace DomainsTest.Biology.Epidemiology.WeeklyReproductionRegression

/-- The calendar of consecutive seasons of `33` weeks, every week being in season. -/
def calendar : SeasonCalendar ℕ where
  inSeason := Set.univ
  season t := t / 33
  firstWeek t := 33 * (t / 33)
  firstWeek_mem t _ := ⟨trivial, by simp⟩
  firstWeek_min t _ u _ h := by
    have : u / 33 = t / 33 := h.symm ▸ rfl
    omega
  contiguous t _ u hu hut := ⟨trivial, by omega⟩

example : calendar.weekInSeason 33 = 1 := by decide

example : calendar.weekInSeason 65 = 33 := by decide

example : calendar.weekInSeason 66 = 1 := by decide

/-- At the first week of a season, the cumulative incidence is the incidence of that week. -/
example (y : Fin 2 → ℕ → ℝ) (i : Fin 2) :
    cumulativeIncidence calendar y i 33 = y i 33 := by
  simp [cumulativeIncidence, calendar]

/-- At the second week of a season, the cumulative incidence is the sum of the first two weeks. -/
example (y : Fin 2 → ℕ → ℝ) (i : Fin 2) :
    cumulativeIncidence calendar y i 34 = y i 33 + y i 34 := by
  simp [cumulativeIncidence, calendar, Finset.sum_Icc_succ_top]

/-- The monomials `1, w, w², w³` are cubic splines on any knots, and `b = 0` has no intercept. -/
example {K : ℕ} (k : Fin (K + 2) → ℝ) (hk : StrictMono k) (h0 : k 0 ≤ 1)
    (h1 : 1 ≤ k (Fin.last (K + 1))) :
    (⟨fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩ : Params ℕ 4).IsAdmissible k
      (fun m w => w ^ (m : ℕ)) := by
  refine ⟨hk, h0, h1, fun m => ⟨((contDiff_id (𝕜 := ℝ) (n := 2)).pow (m : ℕ)).contDiffOn,
    fun j => ?_⟩, ?_⟩
  · exact ⟨Polynomial.X ^ (m : ℕ), by rw [Polynomial.natDegree_X_pow]; omega, by simp⟩
  · simp [Params.forcing]

/-- With `β = 0` and `b = 0` the modelled reproduction number is the baseline `exp α`. -/
example (α : Fin 2 → ℕ → ℝ) (y : Fin 2 → ℕ → ℝ) (B : Fin 4 → ℝ → ℝ) (i : Fin 2) (t : ℕ) :
    effectiveReproductionNumber calendar B ⟨α, fun _ _ => 0, fun _ => 0⟩ y i t =
      Real.exp (α i (t / 33)) := by
  simp [effectiveReproductionNumber, Params.forcing, calendar]

end DomainsTest.Biology.Epidemiology.WeeklyReproductionRegression
