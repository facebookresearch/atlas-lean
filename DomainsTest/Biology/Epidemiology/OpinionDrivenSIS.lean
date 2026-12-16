/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.OpinionDrivenSIS

/-! Tests for the opinion-driven SIS model with the Fig. 1B parameters of Ordorica Arango et al.
(`δ = 3/10`, `k_p = 7/10`, `k_x = 3/10`, `u_0 = 7/10`), `β̄ = 3/4` and `τ_x = 2`, so that
`β̄* = 21/40 < β̄`: direct values of the urgency, the two rates, the field, the IEE, `β̄*`, the
nullcline prevalence, `f₁` and `f₂` at `x = 1/2` (where `artanh (1/2) = (log 3) / 2`), the
state square (a box, not `[-1, 1]²`), the equilibrium set (the IEE for `β̄ < δ` has negative
prevalence and is excluded), an exact root of `f₂` for a second parameter set, and `withBeta`. -/

@[expose] public section

open Real Set

namespace DomainsTest.Biology.Epidemiology.OpinionDrivenSIS

open Domains.Biology.Epidemiology.OpinionDrivenSIS

/-- **Fig. 1B test parameters.** `β̄ = 3/4`, `δ = 3/10`, `τ_x = 2`, `k_p = 7/10`, `k_x = 3/10`,
`u_0 = 7/10`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, Fig. 1 caption and Fig. 2 (`β̄ = 0.75`). -/
noncomputable def P₀ : Params :=
  { beta := 3 / 4, delta := 3 / 10, tau := 2, kp := 7 / 10, kx := 3 / 10, u0 := 7 / 10 }

/-- **Root test parameters.** `β̄ = 2`, `δ = 15/4 - (3/2) log 3`, `τ_x = 3`, `k_p = 2`,
`k_x = 0`, `u_0 = 1/2`, chosen so that `f₂(1/2) = 0` exactly.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, Eq. (7). -/
noncomputable def Q₀ : Params :=
  { beta := 2, delta := 15 / 4 - 3 / 2 * Real.log 3, tau := 3, kp := 2, kx := 0, u0 := 1 / 2 }

private theorem artanh_half : artanh (1 / 2) = Real.log 3 / 2 := by
  rw [artanh_eq_half_log ⟨by norm_num, by norm_num⟩]
  norm_num
  ring

/-- `u(1/2, 2) = 7/20 + 6/5 + 7/10`: `k_p` multiplies `p`, `k_x` multiplies `x²`. -/
example : P₀.urgency (1 / 2) 2 = 9 / 4 := by
  norm_num [Params.urgency, P₀]

/-- The urgency is not `k_p x + k_x p² + u_0` (roles of `p` and `x` swapped). -/
example : P₀.urgency (1 / 2) 2 ≠ 7 / 10 * 2 + 3 / 10 * (1 / 2) ^ 2 + 7 / 10 := by
  norm_num [Params.urgency, P₀]

/-- `ṗ(1/2, 1/3) = (3/4)(4/3)(1/2)(1/2) - (3/10)(1/2) = 1/10`. -/
example : P₀.infectionRate (1 / 2) (1 / 3) = 1 / 10 := by
  norm_num [Params.infectionRate, P₀]

/-- The contact factor is `1 + x`, not `1 - x`. -/
example : P₀.infectionRate (1 / 2) (1 / 3) ≠
    3 / 4 * (1 - 1 / 3) * (1 - 1 / 2) * (1 / 2) - 3 / 10 * (1 / 2) := by
  norm_num [Params.infectionRate, P₀]

/-- `ẋ(0, 1/2) = (-1/2 + tanh (31/80)) / 2`: urgency `u(0, 1/2) = 31/40`, divided by `τ_x = 2`. -/
example : P₀.opinionRate 0 (1 / 2) = (-(1 / 2) + tanh (31 / 80)) / 2 := by
  norm_num [Params.opinionRate, Params.urgency, P₀]

/-- At `p = 0`, `x = 1/2` the opinion relaxes: `ẋ < 0` (`tanh (31/80) < 31/80 < 1/2`). -/
example : P₀.opinionRate 0 (1 / 2) < 0 := by
  have h := abs_tanh_le_abs (31 / 80 : ℝ)
  have h' : tanh (31 / 80 : ℝ) ≤ 31 / 80 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 31 / 80)] at h
    exact (le_abs_self _).trans h
  norm_num [Params.opinionRate, Params.urgency, P₀]
  linarith

/-- At `x = 0` the opinion rate vanishes for every prevalence. -/
example (p : ℝ) : P₀.opinionRate p 0 = 0 := by
  simp [Params.opinionRate]

/-- The field has the infection rate as first and the opinion rate as second component. -/
example : P₀.field ![1 / 2, 1 / 3] 0 = 1 / 10 ∧
    P₀.field ![0, 1 / 2] 1 = (-(1 / 2) + tanh (31 / 80)) / 2 := by
  constructor
  · norm_num [Params.field, Params.infectionRate, P₀]
  · norm_num [Params.field, Params.opinionRate, Params.urgency, P₀]

/-- The field vanishes at the IIFE. -/
example : P₀.field iife = 0 := by
  ext i
  fin_cases i <;> simp [Params.field, Params.infectionRate, Params.opinionRate, iife]

/-- `IEE = (1 - (3/10)/(3/4), 0) = (3/5, 0)`. -/
example : P₀.iee = ![3 / 5, 0] := by
  ext i
  fin_cases i <;> norm_num [Params.iee, P₀]

/-- `β̄* = (3/10)(7/10)/(7/10 - 1 + 7/10) = 21/40`, below `β̄ = 3/4`. -/
example : P₀.betaStar = 21 / 40 ∧ P₀.betaStar < P₀.beta := by
  constructor <;> norm_num [Params.betaStar, P₀]

/-- `p(1/2) = 1 - (3/10)/((3/4)(3/2)) = 11/15`. -/
example : P₀.nullclinePrevalence (1 / 2) = 11 / 15 := by
  norm_num [Params.nullclinePrevalence, P₀]

/-- `f₁(1/2) = (log 3 - 3/40 - 7/10)/(7/10)`, using `artanh (1/2) / (1/2) = log 3`. -/
example : P₀.opinionNullcline (1 / 2) = (Real.log 3 - 31 / 40) / (7 / 10) := by
  simp only [Params.opinionNullcline, P₀, artanh_half]
  ring

/-- Edge convention: `f₁(0) = (0 - 0 - u_0)/k_p = -1` since `artanh 0 / 0 = 0`. -/
example : P₀.opinionNullcline 0 = -1 := by
  norm_num [Params.opinionNullcline, P₀]

/-- `f₂(1/2) = f₁(1/2) + 4/15 - 1`. -/
example : P₀.rootFunction (1 / 2) = (Real.log 3 - 31 / 40) / (7 / 10) - 11 / 15 := by
  simp only [Params.rootFunction, Params.opinionNullcline, P₀, artanh_half]
  ring

/-- `1/2` is an opinionated root for `Q₀`: `f₂(1/2) = (log 3 - 1/2)/2 + δ/3 - 1 = 0`. -/
example : (1 / 2 : ℝ) ∈ Q₀.opinionatedRoots := by
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  simp only [Params.rootFunction, Params.opinionNullcline, Q₀, artanh_half]
  ring

/-- Raising `δ` by `3` moves `f₂(1/2)` to `1`, so `1/2` is no longer a root. -/
example : (1 / 2 : ℝ) ∉ ({ Q₀ with delta := Q₀.delta + 3 } : Params).opinionatedRoots := by
  rintro ⟨-, -, h⟩
  simp only [Params.rootFunction, Params.opinionNullcline, Q₀, artanh_half] at h
  ring_nf at h
  norm_num at h

/-- `0` and `1` are never opinionated roots (`x ≠ 0` and `x ∈ (-1, 1)`). -/
example : (0 : ℝ) ∉ Q₀.opinionatedRoots ∧ (1 : ℝ) ∉ Q₀.opinionatedRoots :=
  ⟨fun h => h.2.1 rfl, fun h => lt_irrefl _ h.1.2⟩

/-- `OEE` state at `x = 1/2`: `(11/15, 1/2)`. -/
example : P₀.oee (1 / 2) = ![11 / 15, 1 / 2] := by
  ext i
  fin_cases i <;> norm_num [Params.oee, Params.nullclinePrevalence, P₀]

/-- `withBeta` changes only `β̄`: the IEE of `β̄ = 2` is `(1 - 3/20, 0)`. -/
example : (P₀.withBeta 2).beta = 2 ∧ (P₀.withBeta 2).delta = 3 / 10 ∧
    (P₀.withBeta 2).iee = ![17 / 20, 0] := by
  refine ⟨rfl, rfl, ?_⟩
  ext i
  fin_cases i <;> norm_num [Params.iee, Params.withBeta, P₀]

/-- `Ω` contains its corners `(1, -1)` and `(0, 1)`. -/
example : (![1, -1] : Fin 2 → ℝ) ∈ stateSquare ∧ (![0, 1] : Fin 2 → ℝ) ∈ stateSquare := by
  constructor <;> refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> norm_num

/-- `Ω` is not `[-1, 1]²`: `(-1/2, 0) ∉ Ω`; and `(1/2, 2) ∉ Ω`. -/
example : (![-1 / 2, 0] : Fin 2 → ℝ) ∉ stateSquare ∧ (![1 / 2, 2] : Fin 2 → ℝ) ∉ stateSquare := by
  constructor
  · intro h
    have := h.1 0
    norm_num at this
  · intro h
    have := h.2 1
    norm_num at this

/-- The IIFE and the IEE are equilibria in `Ω` for `P₀`. -/
example : iife ∈ equilibriaIn P₀ ∧ P₀.iee ∈ equilibriaIn P₀ := by
  refine ⟨⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩, ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩⟩
  · fin_cases i <;> norm_num [iife]
  · fin_cases i <;> norm_num [iife]
  · ext i
    fin_cases i <;> simp [Params.field, Params.infectionRate, Params.opinionRate, iife]
  · fin_cases i <;> norm_num [Params.iee, P₀]
  · fin_cases i <;> norm_num [Params.iee, P₀]
  · ext i
    fin_cases i <;> norm_num [Params.field, Params.infectionRate, Params.opinionRate,
      Params.iee, P₀]

/-- `(1/2, 0)` is in `Ω` but not an equilibrium: `ṗ = 3/16 - 3/20 = 3/80`. -/
example : (![1 / 2, 0] : Fin 2 → ℝ) ∉ equilibriaIn P₀ := by
  rintro ⟨-, h⟩
  have := congrFun h 0
  norm_num [Params.field, Params.infectionRate, P₀] at this

/-- For `β̄ = 1/5 < δ` the IEE `(-1/2, 0)` zeroes the field but lies outside `Ω`, so it is not
in the equilibrium set. -/
example : (P₀.withBeta (1 / 5)).field (P₀.withBeta (1 / 5)).iee = 0 ∧
    (P₀.withBeta (1 / 5)).iee ∉ equilibriaIn (P₀.withBeta (1 / 5)) := by
  have hiee : (P₀.withBeta (1 / 5)).iee = ![-1 / 2, 0] := by
    ext i
    fin_cases i <;> norm_num [Params.iee, Params.withBeta, P₀]
  refine ⟨field_iee _ (by norm_num [Params.withBeta]), ?_⟩
  rintro ⟨h, -⟩
  rw [hiee] at h
  have := h.1 0
  norm_num at this

/-- The general theorems apply to `P₀`: above `β̄*` the IEE is unstable. -/
example : ¬ MathlibExt.Analysis.ODE.IsLyapunovStable P₀.field P₀.iee :=
  iee_not_isLyapunovStable_of_betaStar_lt P₀ (by norm_num [P₀]) (by norm_num [P₀])
    (by norm_num [P₀]) (by norm_num [P₀]) (by norm_num [P₀])
    (by norm_num [Params.betaStar, P₀])

/-- `0` is excluded from the opinionated roots even where the Lean value `f₂(0)` vanishes: for
`β̄ = 3/20`, `f₂(0) = -u_0 / k_p + δ / β̄ - 1 = -1 + 2 - 1 = 0` (`artanh 0 / 0 = 0`). -/
example : (P₀.withBeta (3 / 20)).rootFunction 0 = 0 ∧
    (0 : ℝ) ∉ (P₀.withBeta (3 / 20)).opinionatedRoots := by
  refine ⟨?_, fun h => h.2.1 rfl⟩
  norm_num [Params.rootFunction, Params.opinionNullcline, Params.withBeta, P₀]

/-- `1` is excluded from the opinionated roots even where the Lean value `f₂(1)` vanishes
(`artanh 1 = 0` in Lean): for `β̄ = 21/340`, `f₂(1) = -(k_x + u_0) / k_p + δ / (2 β̄) - 1 = 0`. -/
example : (P₀.withBeta (21 / 340)).rootFunction 1 = 0 ∧
    (1 : ℝ) ∉ (P₀.withBeta (21 / 340)).opinionatedRoots := by
  refine ⟨?_, fun h => lt_irrefl _ h.1.2⟩
  norm_num [Params.rootFunction, Params.opinionNullcline, Params.withBeta, P₀, Real.artanh]

/-- A point where `f₂ < 0` is not a root: for `β̄ = 3`, `artanh (1/2) ≤ 2/3` gives
`f₂(1/2) ≤ (4/3 - 31/40) / (7/10) + 1/15 - 1 < 0`. -/
example : (P₀.withBeta 3).rootFunction (1 / 2) < 0 ∧
    (1 / 2 : ℝ) ∉ (P₀.withBeta 3).opinionatedRoots := by
  have h := artanh_le_div_one_sub_sq (x := 1 / 2) (by norm_num) (by norm_num)
  have hlt : (P₀.withBeta 3).rootFunction (1 / 2) < 0 := by
    simp only [Params.rootFunction, Params.opinionNullcline, Params.withBeta, P₀]
    norm_num at h ⊢
    linarith
  exact ⟨hlt, fun hm => hlt.ne hm.2.2⟩

/-- The opinion rate reads the prevalence through the urgency and divides by `τ_x = 3`: for `Q₀`,
`u(1/2, 1/2) = 2 · 1/2 + 0 + 1/2 = 3/2`, so `ẋ(1/2, 1/2) = (-1/2 + tanh (3/4)) / 3`. -/
example : Q₀.opinionRate (1 / 2) (1 / 2) = (-(1 / 2) + tanh (3 / 4)) / 3 := by
  norm_num [Params.opinionRate, Params.urgency, Q₀]

/-- `β̄*` with `k_p ≠ u_0`: for `u_0 = 1/2`, `β̄* = (3/10)(7/10) / (7/10 - 1 + 1/2) = 21/20`. -/
example : ({ P₀ with u0 := 1 / 2 } : Params).betaStar = 21 / 20 := by
  norm_num [Params.betaStar, P₀]

end DomainsTest.Biology.Epidemiology.OpinionDrivenSIS
