/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.EventBasedReplicator
import Domains.Biology.Dynamics.Logistic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-!
# Tests for the event-based focal-game model

* The source's Hawk–Dove game (its Appendix 3): the frequency field, the size field and the
  density nullcline of the model reduce to the source's Eqs (12), (13) and (15); with the
  parameters of the source's Fig. 6 the nullcline of an all-Hawk population is `-K/9`, negative
  for `K > 0`.
* Exact values at one state: rates, rescaled rates, frequency field and size field of a
  Hawk–Dove population of `30` Hawks and `10` Doves.
* A solution of the per-strategy equations written down explicitly: two strategies with equal
  payoffs, whose abundances are fixed fractions `1/4` and `3/4` of a logistic curve.
* For fixed frequencies: a logistic solution tending to `ñ = 8 > 0`; a solution tending to `0`
  when `ñ = -1/9`, and one when `ñ = 0`; and contrasts showing that the conclusion needs `K > 0`
  and `Φ + ∑_i q_i V_i(q) > 0`.
-/

open Real Filter Set Matrix
open scoped Topology
open MathlibExt.Dynamics.EquilibriumStability MathlibExt.Biology.Dynamics.Logistic
open MathlibExt.Biology.Demography.LifeTable (populationShare)
open Domains.Biology.Ecology.EventBasedReplicator

namespace DomainsTest.Biology.Ecology.EventBasedReplicator

/-! ### The source's Hawk–Dove game -/

/-- The source's Hawk–Dove game with strategies `0` (Hawk) and `1` (Dove): a Hawk survives a
fight with a Hawk with probability `1 - d` and every other encounter surely, so
`s_i(q) = (S q)_i` with `S = [[1 - d, 1], [1, 1]]`, and the fertility matrix is `W P` with
`P = [[1/2, 1], [0, 1/2]]`. -/
noncomputable def hawkDove (W d τF τB WB dB K : ℝ) : Model (Fin 2) where
  focalRate := τF
  backgroundRate := τB
  backgroundFertility := WB
  backgroundDeath := dB
  survival q i := ∑ j, !![1 - d, 1; 1, 1] i j * q j
  fertility := !![W / 2, W; 0, W / 2]
  capacity := K

section HawkDove

variable (W d τF τB WB dB K : ℝ)

theorem hawkDove_survival_zero (q : Fin 2 → ℝ) :
    (hawkDove W d τF τB WB dB K).survival q 0 = (1 - d) * q 0 + q 1 := by
  simp [hawkDove, Fin.sum_univ_two]

theorem hawkDove_survival_one (q : Fin 2 → ℝ) :
    (hawkDove W d τF τB WB dB K).survival q 1 = q 0 + q 1 := by
  simp [hawkDove, Fin.sum_univ_two]

theorem hawkDove_tradeOff_zero (q : Fin 2 → ℝ) :
    ((hawkDove W d τF τB WB dB K).tradeOffMatrix *ᵥ q) 0 = (1 - d) * (W / 2) * q 0 + W * q 1 := by
  rw [Model.tradeOffMatrix_mulVec_apply]
  simp [hawkDove, Fin.sum_univ_two]
  ring

theorem hawkDove_tradeOff_one (q : Fin 2 → ℝ) :
    ((hawkDove W d τF τB WB dB K).tradeOffMatrix *ᵥ q) 1 = W / 2 * q 1 := by
  rw [Model.tradeOffMatrix_mulVec_apply]
  simp [hawkDove, Fin.sum_univ_two]
  ring

theorem hawkDove_capacity : (hawkDove W d τF τB WB dB K).capacity = K := rfl

-- The source's Eq. (12) (time unit `1 / τ_F` with `τ_F = 1`), at the Hawk frequency `qh`.
theorem hawkDove_frequencyField_zero (n qh : ℝ) :
    (hawkDove W d 1 τB WB dB K).frequencyField n ![qh, 1 - qh] 0 =
      qh * (1 - qh) * (1 / 2 * W * (1 - qh * d) * (1 - n / K) - qh * d) := by
  rw [Model.frequencyField_apply]
  simp only [Fin.sum_univ_two, hawkDove_tradeOff_zero, hawkDove_tradeOff_one,
    hawkDove_survival_zero, hawkDove_survival_one, hawkDove_capacity, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

-- The source's Eq. (13), with `Φ = τ_B W_B` and `Ψ = τ_B d_B` for `τ_F = 1`.
theorem hawkDove_sizeField (n qh : ℝ) :
    (hawkDove W d 1 τB WB dB K).sizeField ![qh, 1 - qh] n =
      n * ((τB * WB + 1 / 2 * W * (1 - qh ^ 2 * d)) * (1 - n / K) - qh ^ 2 * d - τB * dB) := by
  simp only [Model.sizeField, Model.backgroundFertilityRate, Model.backgroundMortalityRate,
    Model.rateRatio, Fin.sum_univ_two, hawkDove_tradeOff_zero, hawkDove_tradeOff_one,
    hawkDove_survival_zero, hawkDove_survival_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  simp only [hawkDove, div_one]
  ring

-- The source's Eq. (15): the density nullcline at the Hawk frequency `qh`.
theorem hawkDove_nullcline (qh : ℝ) :
    (hawkDove W d 1 τB WB dB K).nullcline ![qh, 1 - qh] =
      K * (1 - (qh ^ 2 * d + τB * dB) / (1 / 2 * W * (1 - qh ^ 2 * d) + τB * WB)) := by
  simp only [Model.nullcline, Model.backgroundFertilityRate, Model.backgroundMortalityRate,
    Model.rateRatio, Fin.sum_univ_two, hawkDove_tradeOff_zero, hawkDove_tradeOff_one,
    hawkDove_survival_zero, hawkDove_survival_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  simp only [hawkDove, div_one]
  ring_nf

end HawkDove

-- The source's Eq. (14): with `W = 4`, `d = 1` and `n = K / 2`, the frequency nullcline is
-- `q̃ = (W/2 (1 - n/K)) / (d (W/2 (1 - n/K) + 1)) = 1 / 2`, and the frequency field vanishes there.
example (τB WB dB K : ℝ) (hK : K ≠ 0) :
    (hawkDove 4 1 1 τB WB dB K).frequencyField (K / 2) ![1 / 2, 1 - 1 / 2] 0 = 0 := by
  rw [hawkDove_frequencyField_zero]
  field_simp
  ring

-- The parameters of the source's Fig. 6 (`W = 15`, `d = 0.85`, `Ψ = 0.4`, `Φ = 0`): the density
-- nullcline of an all-Hawk population is `K (1 - (0.85 + 0.4) / (7.5 · 0.15)) = -K/9`, negative
-- for `K > 0`.
example (K : ℝ) : (hawkDove 15 (17 / 20) 1 1 0 (2 / 5) K).nullcline ![1, 1 - 1] = -K / 9 := by
  rw [hawkDove_nullcline]
  ring

/-! ### Exact values at one state -/

section State

-- `W = 4`, `d = 1/2`, `τ_F = 2`, `τ_B = 1`, `W_B = 1/2`, `d_B = 1/4`, `K = 100`: then
-- `θ = 1/2`, `Φ = 1/4`, `Ψ = 1/8`; 30 Hawks and 10 Doves, so `n = 40`, `q = (3/4, 1/4)`,
-- `1 - n/K = 3/5`, `V(q) = (7/4, 1/2)`, `s(q) = (5/8, 1)`.
local notation "M₀" => hawkDove 4 (1 / 2) 2 1 (1 / 2) (1 / 4) 100

example : ∑ i, ![(30 : ℝ), 10] i = 40 := by norm_num [Fin.sum_univ_two]

theorem populationShare_state : populationShare ![(30 : ℝ), 10] = ![3 / 4, 1 / 4] := by
  ext i
  fin_cases i <;> norm_num [populationShare, Fin.sum_univ_two]

example : (M₀).backgroundFertilityRate = 1 / 4 ∧ (M₀).backgroundMortalityRate = 1 / 8 := by
  norm_num [Model.backgroundFertilityRate, Model.backgroundMortalityRate, Model.rateRatio,
    hawkDove]

-- The per-capita rates in the time of Eq. (3): `7/5` for Hawks and `13/20` for Doves, so the
-- right-hand side of Eq. (3) is `(42, 13/2)`.
example : (M₀).field ![30, 10] 0 = 42 ∧ (M₀).field ![30, 10] 1 = 13 / 2 := by
  simp only [Model.field, Model.growthRate, populationShare_state, hawkDove_tradeOff_zero,
    hawkDove_tradeOff_one, hawkDove_survival_zero, hawkDove_survival_one]
  norm_num [hawkDove, Fin.sum_univ_two]

-- After rescaling time by `τ_F = 2`: `(21, 13/4)`, summing to `97/4`.
example : (M₀).rescaledField ![30, 10] 0 = 21 ∧ (M₀).rescaledField ![30, 10] 1 = 13 / 4 := by
  simp only [Model.rescaledField, Model.backgroundFertilityRate, Model.backgroundMortalityRate,
    Model.rateRatio, populationShare_state, hawkDove_tradeOff_zero, hawkDove_tradeOff_one,
    hawkDove_survival_zero, hawkDove_survival_one]
  norm_num [hawkDove, Fin.sum_univ_two]

-- The size field: `40 ((1/4 + 23/16) (3/5) + 23/32 - 1 - 1/8) = 97/4`.
example : (M₀).sizeField ![3 / 4, 1 / 4] 40 = 97 / 4 := by
  simp only [Model.sizeField, Model.backgroundFertilityRate, Model.backgroundMortalityRate,
    Model.rateRatio, Fin.sum_univ_two, hawkDove_tradeOff_zero, hawkDove_tradeOff_one,
    hawkDove_survival_zero, hawkDove_survival_one]
  norm_num [hawkDove]

-- The frequency field: `(9/128, -9/128)`, which is also `(r_i n - n_i ∑_j r_j) / n²` for the
-- rescaled rates `r = (21, 13/4)`: `(21 · 40 - 30 · 97/4) / 1600 = 9/128`.
example : (M₀).frequencyField 40 ![3 / 4, 1 / 4] 0 = 9 / 128 ∧
    (M₀).frequencyField 40 ![3 / 4, 1 / 4] 1 = -9 / 128 := by
  simp only [Model.frequencyField_apply, Fin.sum_univ_two, hawkDove_tradeOff_zero,
    hawkDove_tradeOff_one, hawkDove_survival_zero, hawkDove_survival_one]
  norm_num [hawkDove]

end State

/-! ### A solution of the per-strategy equations -/

section Neutral

/-- Two strategies with equal payoffs: every focal game is survived and yields one newborn,
`τ_F = 1`, no background events, `K = 1`. -/
noncomputable def neutral : Model (Fin 2) where
  focalRate := 1
  backgroundRate := 0
  backgroundFertility := 0
  backgroundDeath := 0
  survival _ _ := 1
  fertility := fun _ _ => 1
  capacity := 1

-- The logistic curve `ℓ(t) = e^t / (1 + e^t)` from `ℓ(0) = 1/2`.
theorem logistic_pos (t : ℝ) : 0 < logistic 1 1 (1 / 2) t := by
  have h := logistic_denom_pos (r := 1) (t := t) one_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (Or.inr (by norm_num))
  unfold logistic
  positivity

-- The abundances `(ℓ(t) / 4, 3 ℓ(t) / 4)`: frequencies `(1/4, 3/4)` and size `ℓ(t)`.
noncomputable def neutralSolution (t : ℝ) : Fin 2 → ℝ :=
  fun i => ![1 / 4, 3 / 4] i * logistic 1 1 (1 / 2) t

theorem sum_neutralSolution (t : ℝ) : ∑ i, neutralSolution t i = logistic 1 1 (1 / 2) t := by
  simp only [neutralSolution, Fin.sum_univ_two]
  norm_num
  ring

theorem populationShare_neutralSolution (t : ℝ) :
    populationShare (neutralSolution t) = ![1 / 4, 3 / 4] := by
  ext i
  simp only [populationShare, sum_neutralSolution]
  exact mul_div_cancel_right₀ _ (logistic_pos t).ne'

-- `neutralSolution` solves the per-strategy equations on `[0, ∞)`.
theorem isSolution_neutralSolution : neutral.IsSolution neutralSolution := by
  intro t _
  refine hasDerivWithinAt_pi.2 fun i => ?_
  have hd := hasDerivAt_logistic (r := 1) (K := 1) (x₀ := 1 / 2) (t := t) one_ne_zero
    (logistic_denom_pos one_pos (by norm_num) (Or.inr (by norm_num))).ne'
  refine ((hd.const_mul (![1 / 4, 3 / 4] i)).hasDerivWithinAt).congr_deriv ?_
  simp only [Model.field, Model.growthRate, populationShare_neutralSolution, sum_neutralSolution]
  simp only [neutralSolution, Model.tradeOffMatrix_mulVec_apply]
  fin_cases i <;> simp [neutral, Fin.sum_univ_two] <;> ring

-- The frequencies of `neutralSolution` stay at `(1/4, 3/4)`, where the frequency field
-- vanishes, in step with the frequency equation the model's theorem gives.
example (t : ℝ) (ht : 0 ≤ t) (i : Fin 2) :
    HasDerivWithinAt (fun u => populationShare (neutralSolution (u / neutral.focalRate)) i) 0
      (Ici 0) t := by
  have h := ((neutral.replicator_equations_and_size_attraction.1 (by norm_num [neutral])
    neutralSolution isSolution_neutralSolution).2 t ht (by
      rw [sum_neutralSolution]; exact (logistic_pos _).ne')).1 i
  convert h using 1
  rw [populationShare_neutralSolution, Model.frequencyField_apply]
  fin_cases i <;> simp [neutral, Fin.sum_univ_two, Model.tradeOffMatrix_mulVec_apply] <;> ring

end Neutral

/-! ### The size equation for fixed frequencies -/

-- Doves only (`q = (0, 1)`) with `W = 4`, `Φ = 1/2`, `Ψ = 1/2`, `K = 10`:
-- `c = Φ + ∑_i q_i V_i(q) = 1/2 + 2 = 5/2` and `ñ = (1 - (1/2 + 1 - 1) / (5/2)) · 10 = 8`, and the
-- size field is `n ((5/2) (1 - n/10) - 1/2) = 2 n (1 - n/8)`.
section Persistence

local notation "M₁" => hawkDove 4 (1 / 2) 1 1 (1 / 2) (1 / 2) 10

theorem persistence_c : 0 < (M₁).backgroundFertilityRate +
    ∑ i, ![(0 : ℝ), 1] i * ((M₁).tradeOffMatrix *ᵥ ![0, 1]) i := by
  simp only [Model.backgroundFertilityRate, Model.rateRatio, Fin.sum_univ_two,
    hawkDove_tradeOff_zero, hawkDove_tradeOff_one]
  norm_num [hawkDove]

theorem persistence_nullcline : (M₁).nullcline ![0, 1] = 8 := by
  simp only [Model.nullcline, Model.backgroundFertilityRate, Model.backgroundMortalityRate,
    Model.rateRatio, Fin.sum_univ_two, hawkDove_tradeOff_zero, hawkDove_tradeOff_one,
    hawkDove_survival_zero, hawkDove_survival_one]
  norm_num [hawkDove]

theorem persistence_sizeField (N : ℝ) : (M₁).sizeField ![0, 1] N = 2 * N * (1 - N / 8) := by
  simp only [Model.sizeField, Model.backgroundFertilityRate, Model.backgroundMortalityRate,
    Model.rateRatio, Fin.sum_univ_two, hawkDove_tradeOff_zero, hawkDove_tradeOff_one,
    hawkDove_survival_zero, hawkDove_survival_one]
  norm_num [hawkDove]
  ring

-- The logistic curve with rate `2` and capacity `8` from `n(0) = 1` solves the size equation.
theorem persistence_solution :
    IsIntegralCurveOn (logistic 2 8 1) (fun _ => (M₁).sizeField ![0, 1]) (Ici 0) := by
  intro t ht
  dsimp only
  rw [persistence_sizeField]
  exact (hasDerivAt_logistic (by norm_num) (logistic_denom_pos (by norm_num) one_pos
    (Or.inl (mul_nonneg (by norm_num) ht))).ne').hasDerivWithinAt

-- The model's theorem: it tends to `ñ = 8`, as the explicit formula shows too.
example : Tendsto (logistic 2 8 1) atTop (𝓝 8) := by
  have h := (((M₁).replicator_equations_and_size_attraction.2.2.2 (by norm_num [hawkDove])
    ![0, 1] persistence_c).2.2.2.1 (by rw [persistence_nullcline]; norm_num)).2
    (logistic 2 8 1) persistence_solution (by rw [mem_Ioi, logistic_zero _ (by norm_num)]; norm_num)
  rwa [persistence_nullcline] at h

example : Tendsto (logistic 2 8 1) atTop (𝓝 8) := tendsto_logistic_atTop (by norm_num) one_pos

end Persistence

-- All Hawks (`q = (1, 0)`) with the parameters of the source's Fig. 6 and `K = 1`:
-- `c = Φ + V_H(q) = 0 + (1 - 17/20) · 15/2 = 9/8`, `ñ = -1/9`, and the size field is
-- `(9/8) n (-1/9 - n) = -(1/8) n (1 + 9 n)`.
section Extinction

local notation "M₂" => hawkDove 15 (17 / 20) 1 1 0 (2 / 5) 1

theorem extinction_c : 0 < (M₂).backgroundFertilityRate +
    ∑ i, ![(1 : ℝ), 0] i * ((M₂).tradeOffMatrix *ᵥ ![1, 0]) i := by
  simp only [Model.backgroundFertilityRate, Model.rateRatio, Fin.sum_univ_two,
    hawkDove_tradeOff_zero, hawkDove_tradeOff_one]
  norm_num [hawkDove]

theorem extinction_nullcline : (M₂).nullcline ![1, 0] = -1 / 9 := by
  simp only [Model.nullcline, Model.backgroundFertilityRate, Model.backgroundMortalityRate,
    Model.rateRatio, Fin.sum_univ_two, hawkDove_tradeOff_zero, hawkDove_tradeOff_one,
    hawkDove_survival_zero, hawkDove_survival_one]
  norm_num [hawkDove]

theorem extinction_sizeField (N : ℝ) :
    (M₂).sizeField ![1, 0] N = -(1 / 8) * N * (1 - N / (-1 / 9)) := by
  simp only [Model.sizeField, Model.backgroundFertilityRate, Model.backgroundMortalityRate,
    Model.rateRatio, Fin.sum_univ_two, hawkDove_tradeOff_zero, hawkDove_tradeOff_one,
    hawkDove_survival_zero, hawkDove_survival_one]
  norm_num [hawkDove]
  ring

-- The denominator `-1/9 + (e^{-t/8} - 1)` of the logistic formula below is negative for `t ≥ 0`.
theorem extinction_denom (t : ℝ) (ht : 0 ≤ t) :
    -1 / 9 + 1 * (exp (-(1 / 8) * t) - 1) ≠ 0 := by
  have : exp (-(1 / 8) * t) ≤ 1 := exp_le_one_iff.2 (by linarith)
  linarith

-- The curve `n(t) = 1 / (10 e^{t/8} - 9)`, the logistic formula with rate `-1/8` and
-- capacity `-1/9` from `n(0) = 1`, solves the size equation.
theorem extinction_solution :
    IsIntegralCurveOn (logistic (-(1 / 8)) (-1 / 9) 1) (fun _ => (M₂).sizeField ![1, 0])
      (Ici 0) := by
  intro t ht
  dsimp only
  rw [extinction_sizeField]
  exact (hasDerivAt_logistic (by norm_num) (extinction_denom t ht)).hasDerivWithinAt

-- The model's theorem: the population dies out, so this solution does not tend to `ñ = -1/9`.
theorem extinction_tendsto : Tendsto (logistic (-(1 / 8)) (-1 / 9) 1) atTop (𝓝 0) :=
  (((M₂).replicator_equations_and_size_attraction.2.2.2 (by norm_num [hawkDove]) ![1, 0]
    extinction_c).2.2.2.2 (by rw [extinction_nullcline]; norm_num)).2 _ extinction_solution
    (by rw [mem_Ioi, logistic_zero _ (by norm_num)]; norm_num)

example : ¬ Tendsto (logistic (-(1 / 8)) (-1 / 9) 1) atTop (𝓝 ((M₂).nullcline ![1, 0])) := by
  intro h
  rw [extinction_nullcline] at h
  have := tendsto_nhds_unique h extinction_tendsto
  norm_num at this

end Extinction

-- The boundary case `ñ = 0`: Doves only with `W = 2`, `Φ = 0`, `Ψ = 1` and `K = 1`, so
-- `c = 1`, `ñ = (1 - (1 + 1 - 1) / 1) · 1 = 0` and the size field is `-n²`; from `n(0) = 1` the
-- solution `1 / (1 + t)` tends to `0`.
section Boundary

local notation "M₃" => hawkDove 2 (1 / 2) 1 1 0 1 1

theorem boundary_c : 0 < (M₃).backgroundFertilityRate +
    ∑ i, ![(0 : ℝ), 1] i * ((M₃).tradeOffMatrix *ᵥ ![0, 1]) i := by
  simp only [Model.backgroundFertilityRate, Model.rateRatio, Fin.sum_univ_two,
    hawkDove_tradeOff_zero, hawkDove_tradeOff_one]
  norm_num [hawkDove]

theorem boundary_nullcline : (M₃).nullcline ![0, 1] = 0 := by
  simp only [Model.nullcline, Model.backgroundFertilityRate, Model.backgroundMortalityRate,
    Model.rateRatio, Fin.sum_univ_two, hawkDove_tradeOff_zero, hawkDove_tradeOff_one,
    hawkDove_survival_zero, hawkDove_survival_one]
  norm_num [hawkDove]

theorem boundary_sizeField (N : ℝ) : (M₃).sizeField ![0, 1] N = -N ^ 2 := by
  simp only [Model.sizeField, Model.backgroundFertilityRate, Model.backgroundMortalityRate,
    Model.rateRatio, Fin.sum_univ_two, hawkDove_tradeOff_zero, hawkDove_tradeOff_one,
    hawkDove_survival_zero, hawkDove_survival_one]
  norm_num [hawkDove]
  ring

theorem boundary_solution :
    IsIntegralCurveOn (fun t => (1 + t)⁻¹) (fun _ => (M₃).sizeField ![0, 1]) (Ici 0) := by
  intro t ht
  dsimp only
  rw [boundary_sizeField]
  have h1 : (1 + t) ≠ 0 := by rw [mem_Ici] at ht; positivity
  refine (((hasDerivAt_id' t).const_add 1).inv h1).hasDerivWithinAt.congr_deriv ?_
  field_simp

example : Tendsto (fun t : ℝ => (1 + t)⁻¹) atTop (𝓝 0) :=
  (((M₃).replicator_equations_and_size_attraction.2.2.2 (by norm_num [hawkDove]) ![0, 1]
    boundary_c).2.2.2.2 boundary_nullcline.le).2 _ boundary_solution (by norm_num)

end Boundary

/-! ### Contrasts: the conditions `K > 0` and `c > 0` -/

-- `K = -1 < 0`: Doves only with `W = 2`, `Φ = 0`, `Ψ = 2`, so `c = 1 > 0` and
-- `ñ = (1 - (2 + 1 - 1) / 1) · (-1) = 1 > 0`, but the size field is `n (n - 1)`: from
-- `n(0) = 1/2` the solution `e^{-t} / (1 + e^{-t})` stays at most `1/2` and does not tend to `ñ`.
section NegativeCapacity

local notation "M₄" => hawkDove 2 (1 / 2) 1 1 0 2 (-1)

theorem negCap_c : 0 < (M₄).backgroundFertilityRate +
    ∑ i, ![(0 : ℝ), 1] i * ((M₄).tradeOffMatrix *ᵥ ![0, 1]) i := by
  simp only [Model.backgroundFertilityRate, Model.rateRatio, Fin.sum_univ_two,
    hawkDove_tradeOff_zero, hawkDove_tradeOff_one]
  norm_num [hawkDove]

theorem negCap_nullcline : (M₄).nullcline ![0, 1] = 1 := by
  simp only [Model.nullcline, Model.backgroundFertilityRate, Model.backgroundMortalityRate,
    Model.rateRatio, Fin.sum_univ_two, hawkDove_tradeOff_zero, hawkDove_tradeOff_one,
    hawkDove_survival_zero, hawkDove_survival_one]
  norm_num [hawkDove]

theorem negCap_sizeField (N : ℝ) : (M₄).sizeField ![0, 1] N = -1 * N * (1 - N / 1) := by
  simp only [Model.sizeField, Model.backgroundFertilityRate, Model.backgroundMortalityRate,
    Model.rateRatio, Fin.sum_univ_two, hawkDove_tradeOff_zero, hawkDove_tradeOff_one,
    hawkDove_survival_zero, hawkDove_survival_one]
  norm_num [hawkDove]
  ring

theorem negCap_denom (t : ℝ) : 0 < 1 + 1 / 2 * (exp (-1 * t) - 1) := by
  nlinarith [exp_pos (-1 * t)]

theorem negCap_solution :
    IsIntegralCurveOn (logistic (-1) 1 (1 / 2)) (fun _ => (M₄).sizeField ![0, 1]) (Ici 0) := by
  intro t _
  dsimp only
  rw [negCap_sizeField]
  exact (hasDerivAt_logistic one_ne_zero (negCap_denom t).ne').hasDerivWithinAt

theorem negCap_le (t : ℝ) (ht : 0 ≤ t) : logistic (-1) 1 (1 / 2) t ≤ 1 / 2 := by
  have h1 : exp (-1 * t) ≤ 1 := exp_le_one_iff.2 (by linarith)
  unfold logistic
  rw [div_le_iff₀ (negCap_denom t)]
  nlinarith

example : ¬ Tendsto (logistic (-1) 1 (1 / 2)) atTop (𝓝 ((M₄).nullcline ![0, 1])) := by
  intro h
  rw [negCap_nullcline] at h
  have := le_of_tendsto h (eventually_atTop.2 ⟨0, negCap_le⟩)
  norm_num at this

end NegativeCapacity

-- `c = 0`: no fertility (`W = 0`, `W_B = 0`) and `Ψ = 1/2`, Doves only, `K = 2`. With
-- `x / 0 = 0` the nullcline is `(1 - (1/2) / 0) · 2 = 2 > 0`, but the size field is `-n / 2`:
-- from `n(0) = 1` the solution `e^{-t/2}` stays at most `1` and does not tend to it.
section NoFertility

local notation "M₅" => hawkDove 0 (1 / 2) 1 1 0 (1 / 2) 2

theorem noFert_c : (M₅).backgroundFertilityRate +
    ∑ i, ![(0 : ℝ), 1] i * ((M₅).tradeOffMatrix *ᵥ ![0, 1]) i = 0 := by
  simp only [Model.backgroundFertilityRate, Model.rateRatio, Fin.sum_univ_two,
    hawkDove_tradeOff_zero, hawkDove_tradeOff_one]
  norm_num [hawkDove]

theorem noFert_nullcline : (M₅).nullcline ![0, 1] = 2 := by
  simp only [Model.nullcline, Model.backgroundFertilityRate, Model.backgroundMortalityRate,
    Model.rateRatio, Fin.sum_univ_two, hawkDove_tradeOff_zero, hawkDove_tradeOff_one,
    hawkDove_survival_zero, hawkDove_survival_one]
  norm_num [hawkDove]

theorem noFert_sizeField (N : ℝ) : (M₅).sizeField ![0, 1] N = -(1 / 2) * N := by
  simp only [Model.sizeField, Model.backgroundFertilityRate, Model.backgroundMortalityRate,
    Model.rateRatio, Fin.sum_univ_two, hawkDove_tradeOff_zero, hawkDove_tradeOff_one,
    hawkDove_survival_zero, hawkDove_survival_one]
  norm_num [hawkDove]
  ring

theorem noFert_solution :
    IsIntegralCurveOn (fun t => exp (-(1 / 2) * t)) (fun _ => (M₅).sizeField ![0, 1]) (Ici 0) := by
  intro t _
  dsimp only
  rw [noFert_sizeField]
  refine (((hasDerivAt_id' t).const_mul (-(1 / 2) : ℝ)).exp).hasDerivWithinAt.congr_deriv ?_
  ring

example : ¬ Tendsto (fun t => exp (-(1 / 2) * t)) atTop (𝓝 ((M₅).nullcline ![0, 1])) := by
  intro h
  rw [noFert_nullcline] at h
  have := le_of_tendsto h (eventually_atTop.2 ⟨0, fun t ht => exp_le_one_iff.2 (by linarith)⟩)
  norm_num at this

end NoFertility

end DomainsTest.Biology.Ecology.EventBasedReplicator
