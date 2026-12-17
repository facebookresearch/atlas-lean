/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.SequentialCalibration
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests for online binary forecasting

* Against a fair coin, the forecaster that always forecasts `1/2` sees each pair of bits of the
  first two rounds with probability `1/4`; its calibration error after two rounds is `1` when the
  two bits agree and `0` otherwise, so its expected calibration error is `1/2`.
* The adaptive adversary that plays `1` exactly when the previous forecast was below `1/2` reads
  the forecasts: against the forecaster that always forecasts `0`, the play of two rounds is
  deterministic, with bits `0, 1`, and the expected calibration error is `1`.
* Against every adversary, the forecaster that picks `0` or `1` with probability `1/2` has
  expected calibration error exactly `1/2` after one round: the adversary does not see the
  forecast of the round, whereas an adversary that saw it could force the error `1`.
-/

namespace Cslib.MachineLearning.SequentialCalibrationTests

open MeasureTheory Finset MathlibExt.GameTheory.DeterministicCalibration
open Cslib.MachineLearning.SequentialCalibration

/-- The forecaster whose only allowed forecast is `v ∈ [0, 1]`. -/
noncomputable def constantForecaster (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) : Forecaster where
  allowed := {v}
  allowed_subset := by simpa using hv
  forecast _ _ := PMF.pure ⟨v, mem_singleton_self v⟩

@[simp]
theorem constantForecaster_forecast (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) (t : ℕ)
    (h : Fin t → ℝ × Bool) :
    (constantForecaster v hv).forecast t h = PMF.pure ⟨v, mem_singleton_self v⟩ := rfl

/-- The adversary that flips a fair coin in every round. -/
noncomputable def fairCoin : AdaptiveAdversary := fun _ _ ↦
  PMF.ofFintype (fun _ ↦ 2⁻¹) (by rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two)

theorem fairCoin_apply (t : ℕ) (h : Fin t → ℝ × Bool) (y : Bool) : fairCoin t h y = 2⁻¹ :=
  PMF.ofFintype_apply _ _

/-- The adaptive adversary that plays `0` in the first round and then `1` exactly when the
forecast of the previous round was below `1/2`. -/
noncomputable def contrarian : AdaptiveAdversary := fun t h ↦
  if ht : 0 < t then PMF.pure (decide ((h ⟨t - 1, by omega⟩).1 < 1 / 2)) else PMF.pure false

/-- The forecaster that always forecasts `1/2`. -/
noncomputable abbrev halfForecaster : Forecaster := constantForecaster (1 / 2) (by norm_num)

/-- The forecast `1/2`, as an allowed forecast of `halfForecaster`. -/
noncomputable abbrev halfValue : halfForecaster.allowed := ⟨1 / 2, mem_singleton_self _⟩

/-- The forecaster that always forecasts `0`. -/
noncomputable abbrev zeroForecaster : Forecaster := constantForecaster 0 (by norm_num)

/-- The forecast `0`, as an allowed forecast of `zeroForecaster`. -/
noncomputable abbrev zeroValue : zeroForecaster.allowed := ⟨0, mem_singleton_self _⟩

theorem snoc_snoc_zero {β : Type*} (h₀ : Fin 0 → β) (a b : β) :
    (Fin.snoc (Fin.snoc h₀ a) b : Fin 2 → β) 0 = a := rfl

theorem snoc_snoc_one {β : Type*} (h₀ : Fin 0 → β) (a b : β) :
    (Fin.snoc (Fin.snoc h₀ a) b : Fin 2 → β) 1 = b := rfl

/-- Sums over the sequences of length `n + 1`, split by their last term. -/
theorem sum_snoc {β : Type*} [Fintype β] {n : ℕ} (f : (Fin (n + 1) → β) → ℝ) :
    ∑ h, f h = ∑ h : Fin n → β, ∑ b, f (Fin.snoc h b) := by
  rw [← (Fin.snocEquiv fun _ ↦ β).sum_comp, Fintype.sum_prod_type_right]
  rfl

/-- `1/2` is the only allowed forecast of `halfForecaster`. -/
theorem sum_half_allowed (f : halfForecaster.allowed → ℝ) : ∑ p, f p = f halfValue :=
  Fintype.sum_eq_single halfValue fun p hp ↦ (hp (Subtype.ext (mem_singleton.mp p.2))).elim

/-- The calibration error of a constant forecaster: if every forecast is `v`, then
`T · l1CalibrationError` is `|m - v T|`, where `m` is the number of rounds with bit `1`. -/
theorem mul_l1CalibrationError_constant {v : ℝ} {hv : v ∈ Set.Icc (0 : ℝ) 1} {T : ℕ}
    (h : Fin T → (constantForecaster v hv).allowed × Bool) :
    (T : ℝ) * l1CalibrationError (fun t ↦ ((h t).1 : ℝ)) (fun t ↦ (h t).2) =
      |(#{t | (h t).2 = true} : ℝ) - v * T| := by
  have hval (t : Fin T) : ((h t).1 : ℝ) = v := mem_singleton.mp (h t).1.2
  rw [mul_l1CalibrationError_eq_sum {v} (fun t ↦ (h t).1.2), sum_singleton]
  simp only [hval, true_and, filter_true, card_univ, Fintype.card_fin]

/-- Against a fair coin, each pair of bits of the first two rounds has probability `1/4`. -/
theorem playLaw_half_fairCoin (h₀ : Fin 0 → halfForecaster.allowed × Bool) (y₀ y₁ : Bool) :
    halfForecaster.playLaw fairCoin 2
      (Fin.snoc (Fin.snoc h₀ (halfValue, y₀)) (halfValue, y₁)) = 4⁻¹ := by
  rw [Forecaster.playLaw_succ_snoc, Forecaster.playLaw_succ_snoc, Subsingleton.elim h₀ finZeroElim]
  simp only [Forecaster.playLaw_zero, constantForecaster_forecast, PMF.pure_apply_self,
    fairCoin_apply, one_mul, mul_one]
  rw [← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

/-- Against a fair coin, the forecaster that always forecasts `1/2` has expected calibration
error `1/2` after two rounds. -/
example : halfForecaster.expectedCalibrationError fairCoin 2 = 1 / 2 := by
  rw [Forecaster.expectedCalibrationError_eq_sum, sum_snoc, sum_snoc, Fintype.sum_unique]
  simp only [Fintype.sum_prod_type, sum_half_allowed, Fintype.sum_bool, playLaw_half_fairCoin,
    mul_l1CalibrationError_constant, card_filter, Fin.sum_univ_two, snoc_snoc_zero,
    snoc_snoc_one]
  norm_num

/-- Against the adversary that plays `1` exactly when the previous forecast was below `1/2`, the
forecaster that always forecasts `0` has expected calibration error `1` after two rounds. -/
example : zeroForecaster.expectedCalibrationError contrarian 2 = 1 := by
  have hlaw : zeroForecaster.playLaw contrarian 2 =
      PMF.pure (Fin.snoc (Fin.snoc finZeroElim (zeroValue, false)) (zeroValue, true)) := by
    simp only [Forecaster.playLaw_succ, Forecaster.playLaw_zero, constantForecaster_forecast,
      contrarian, PMF.pure_bind, PMF.pure_map, lt_self_iff_false, dite_false, zero_lt_one,
      dite_true]
    norm_num [Fin.snoc]
  rw [Forecaster.expectedCalibrationError, hlaw, PMF.toMeasure_pure, integral_dirac,
    mul_l1CalibrationError_constant]
  simp only [card_filter, Fin.sum_univ_two, snoc_snoc_zero, snoc_snoc_one]
  norm_num

/-- The forecaster with allowed forecasts `0` and `1` that picks each with probability `1/2` in
every round. -/
noncomputable def coinForecaster : Forecaster where
  allowed := {0, 1}
  allowed_subset := by simp [Set.insert_subset_iff]
  forecast _ _ := PMF.ofFintype (fun _ ↦ 2⁻¹) (by
    rw [sum_const, card_univ, Fintype.card_coe, card_pair (by norm_num), two_nsmul,
      ENNReal.inv_two_add_inv_two])

theorem coinForecaster_forecast (t : ℕ) (h : Fin t → ℝ × Bool) (p : coinForecaster.allowed) :
    coinForecaster.forecast t h p = 2⁻¹ :=
  rfl

/-- The allowed forecast `0` of `coinForecaster`. -/
noncomputable abbrev coinZero : coinForecaster.allowed := ⟨0, by simp [coinForecaster]⟩

/-- The allowed forecast `1` of `coinForecaster`. -/
noncomputable abbrev coinOne : coinForecaster.allowed := ⟨1, by simp [coinForecaster]⟩

theorem snoc_zero_one {β : Type*} (h₀ : Fin 0 → β) (a : β) :
    (Fin.snoc h₀ a : Fin 1 → β) 0 = a := rfl

/-- `0` and `1` are the allowed forecasts of `coinForecaster`. -/
theorem sum_coin_allowed (f : coinForecaster.allowed → ℝ) :
    ∑ p, f p = f coinZero + f coinOne := by
  refine Fintype.sum_eq_add coinZero coinOne (by simp [Subtype.ext_iff]) fun x hx ↦ ?_
  have hx' : (x : ℝ) ∈ ({0, 1} : Finset ℝ) := x.2
  rcases mem_insert.mp hx' with h | h
  · exact (hx.1 (Subtype.ext h)).elim
  · exact (hx.2 (Subtype.ext (mem_singleton.mp h))).elim

/-- In the first round of `coinForecaster` against `A`, the forecast `p` and the bit `y` have
probability `1/2` times the probability of `y` under `A`'s law of the first bit. -/
theorem playLaw_coin (A : AdaptiveAdversary) (h₀ : Fin 0 → coinForecaster.allowed × Bool)
    (p : coinForecaster.allowed) (y : Bool) :
    coinForecaster.playLaw A 1 (Fin.snoc h₀ (p, y)) = 2⁻¹ * A 0 finZeroElim y := by
  rw [Forecaster.playLaw_succ_snoc, Subsingleton.elim h₀ finZeroElim]
  simp only [Forecaster.playLaw_zero, PMF.pure_apply_self, one_mul, coinForecaster_forecast]
  congr 1
  exact congrArg (fun g ↦ A 0 g y) (Subsingleton.elim _ _)

/-- The calibration error of one round is `|y - p|` for the forecast `p` and the bit `y`. -/
theorem one_mul_l1CalibrationError (F : Forecaster) (h : Fin 1 → F.allowed × Bool) :
    ((1 : ℕ) : ℝ) * l1CalibrationError (fun t ↦ ((h t).1 : ℝ)) (fun t ↦ (h t).2) =
      |(if (h 0).2 then 1 else 0) - ((h 0).1 : ℝ)| := by
  have hmem (t : Fin 1) : ((h t).1 : ℝ) ∈ ({((h 0).1 : ℝ)} : Finset ℝ) := by
    rw [Subsingleton.elim t 0]
    exact mem_singleton_self _
  rw [mul_l1CalibrationError_eq_sum _ hmem, sum_singleton]
  simp only [card_filter, Fin.sum_univ_one, true_and, ite_true]
  cases (h 0).2 <;> simp

/-- Against every adversary, the forecaster that picks `0` or `1` with probability `1/2` has
expected calibration error exactly `1/2` after one round: the adversary does not see the forecast
of the round, whereas an adversary that saw it could force the error `1`. -/
example (A : AdaptiveAdversary) : coinForecaster.expectedCalibrationError A 1 = 1 / 2 := by
  have hq : (A 0 finZeroElim true).toReal + (A 0 finZeroElim false).toReal = 1 := by
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    have h1 := (A 0 finZeroElim).tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at h1
    rw [h1, ENNReal.toReal_one]
  rw [Forecaster.expectedCalibrationError_eq_sum, sum_snoc, Fintype.sum_unique]
  simp only [Fintype.sum_prod_type, sum_coin_allowed, Fintype.sum_bool, playLaw_coin,
    one_mul_l1CalibrationError, snoc_zero_one]
  norm_num
  linarith

end Cslib.MachineLearning.SequentialCalibrationTests
