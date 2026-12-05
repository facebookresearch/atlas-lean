/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.LinearMixtureMDP
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FinCases

/-!
# Tests for linear mixture Markov decision processes

* Two states, one action and two stages whose kernels differ, uniform and then a Dirac mass at
  `true`: with the features `φ(false | s, a) = (1/2, 1/2)` and `φ(true | s, a) = (1/2, -1/2)`
  and the parameters `θ 0 = (1, 0)` and `θ 1 = (1, -1)`, the process is a `2`-bounded linear
  mixture MDP, one feature map serving both stages. `linear_mixture_moments` gives the variance
  of the indicator of `true`: `1 / 4` at the first stage and `0` at the second.
* The countably infinite set of states `ℕ`, one action and the kernel `P(n | s, a) = 2⁻¹ ^ (n + 1)`:
  with the one-dimensional features `φ(n | s, a) = 2⁻¹ ^ (n + 1)` and the parameter `θ = 1`, the
  process is a `1`-bounded linear mixture MDP whose sums `φ_V` are genuine series, and
  `linear_mixture_moments` gives the probability `1 / 2` of the state `0`.
* A discounted process on one state is a `1`-bounded discounted linear mixture MDP.
* Features whose sum over the states has norm `2` are not admissible, and no `1 / 2`-bounded
  linear mixture MDP exists on two states and one action (`one_le_of_isLinearMixtureMDP`).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.LinearMixtureMDPTest

open Cslib.Algorithms.Lean.MarkovDecision
open scoped InnerProductSpace ENNReal

/-! ### Two states, two stages -/

/-- `φ(true | s, a) = (1/2, -1/2)` and `φ(false | s, a) = (1/2, 1/2)`. -/
noncomputable def feature : Bool → Unit → Bool → EuclideanSpace ℝ (Fin 2) :=
  fun _ _ s' => if s' then !₂[1 / 2, -1 / 2] else !₂[1 / 2, 1 / 2]

theorem feature_admissible : IsAdmissibleFeatureMap feature := by
  intro V hV s a
  refine ⟨(hasSum_fintype _).summable, ?_⟩
  have h0 := hV true
  have h1 := hV false
  rw [← sq_le_one_iff₀ (norm_nonneg _), valueFeature, tsum_fintype, Fintype.sum_bool,
    EuclideanSpace.real_norm_sq_eq]
  simp only [feature, ↓reduceIte, Bool.false_eq_true]
  simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp
  nlinarith [h0.1, h0.2, h1.1, h1.2]

/-- Reward `1`; the uniform kernel at stage `0` and the Dirac mass at `true` at stage `1`. -/
noncomputable def twoStage : CountableEpisodicMDP Bool Unit 2 where
  reward _ _ _ := 1
  reward_mem_Icc _ _ _ := ⟨zero_le_one, le_rfl⟩
  trans h _ _ := if h = 0 then PMF.uniformFintype Bool else PMF.pure true

/-- `θ 0 = (1, 0)` and `θ 1 = (1, -1)`. -/
noncomputable def twoStageParam : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun h => if h = 0 then !₂[1, 0] else !₂[1, -1]

theorem twoStage_trans (h : Fin 2) (s : Bool) (a : Unit) (s' : Bool) :
    (twoStage.trans h s a s').toReal = ⟪feature s a s', twoStageParam h⟫_ℝ := by
  fin_cases h <;> cases s' <;>
    simp [twoStage, twoStageParam, feature, PiLp.inner_apply, Fin.sum_univ_two,
      PMF.pure_apply]
  norm_num

example : IsLinearMixtureMDP 2 2 twoStage := by
  refine ⟨feature, twoStageParam, feature_admissible, fun h => ?_, twoStage_trans⟩
  fin_cases h
  · simp [twoStageParam, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · simp only [twoStageParam, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

/-- The indicator of `true`. -/
def indTrue : Bool → ℝ := fun b => if b then 1 else 0

theorem indTrue_bounded : ∃ C, ∀ b, |indTrue b| ≤ C :=
  ⟨1, fun b => by cases b <;> simp [indTrue]⟩

/-- Under the uniform kernel the indicator of `true` has variance `1 / 4`, from
`linear_mixture_moments`: `⟪φ_{V²}, θ 0⟫ - ⟪φ_V, θ 0⟫ ^ 2 = 1 / 2 - (1 / 2) ^ 2`. -/
example : (twoStage.trans 0 false ()).expect (fun s' => indTrue s' ^ 2) -
    (twoStage.trans 0 false ()).expect indTrue ^ 2 = 1 / 4 := by
  rw [(linear_mixture_moments feature_admissible twoStage_trans indTrue_bounded 0 false ()).2.2]
  simp [valueFeature, tsum_fintype, indTrue, feature, twoStageParam, PiLp.inner_apply,
    Fin.sum_univ_two]
  norm_num

/-- Under the Dirac mass at `true` the indicator of `true` has variance `0`. -/
example : (twoStage.trans 1 false ()).expect (fun s' => indTrue s' ^ 2) -
    (twoStage.trans 1 false ()).expect indTrue ^ 2 = 0 := by
  rw [(linear_mixture_moments feature_admissible twoStage_trans indTrue_bounded 1 false ()).2.2]
  simp [valueFeature, tsum_fintype, indTrue, feature, twoStageParam, PiLp.inner_apply,
    Fin.sum_univ_two]
  norm_num

/-! ### Countably many states -/

/-- The distribution on `ℕ` with mass `2⁻¹ ^ (n + 1)` at `n`. -/
noncomputable def halfGeometric : PMF ℕ :=
  ⟨fun n => 2⁻¹ ^ (n + 1), by
    rw [CompleteLattice.summable.hasSum_iff]
    simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
      inv_inv]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

theorem halfGeometric_toReal (n : ℕ) : (halfGeometric n).toReal = 2⁻¹ ^ (n + 1) := by
  change ((2⁻¹ : ℝ≥0∞) ^ (n + 1)).toReal = _
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

/-- `φ(n | s, a) = 2⁻¹ ^ (n + 1)` in `ℝ¹`. -/
noncomputable def geomFeature : ℕ → Unit → ℕ → EuclideanSpace ℝ (Fin 1) :=
  fun _ _ n => !₂[2⁻¹ ^ (n + 1)]

theorem summable_half_pow_succ : Summable fun n : ℕ => (2⁻¹ : ℝ) ^ (n + 1) := by
  simp_rw [pow_succ']
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

theorem tsum_half_pow_succ : ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) = 1 := by
  simp_rw [pow_succ']
  rw [tsum_mul_left, tsum_geometric_inv_two]
  norm_num

theorem geomFeature_admissible : IsAdmissibleFeatureMap geomFeature := by
  intro V hV s a
  have hb : ∀ n, ‖V n • geomFeature s a n‖ ≤ 2⁻¹ ^ (n + 1) := fun n => by
    rw [norm_smul, Real.norm_eq_abs]
    simp only [geomFeature, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_sq (by positivity), abs_of_nonneg (hV n).1]
    exact mul_le_of_le_one_left (by positivity) (hV n).2
  have hnorm : Summable fun n => ‖V n • geomFeature s a n‖ :=
    summable_half_pow_succ.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨Summable.of_norm hnorm, ?_⟩
  calc ‖valueFeature geomFeature V s a‖ ≤ ∑' n, ‖V n • geomFeature s a n‖ :=
        norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n : ℕ, (2⁻¹ : ℝ) ^ (n + 1) := hnorm.tsum_le_tsum hb summable_half_pow_succ
    _ = 1 := tsum_half_pow_succ

/-- Zero reward and the kernel `halfGeometric` at every state and action. -/
noncomputable def geomMDP : CountableEpisodicMDP ℕ Unit 1 where
  reward _ _ _ := 0
  reward_mem_Icc _ _ _ := ⟨le_rfl, zero_le_one⟩
  trans _ _ _ := halfGeometric

theorem geomMDP_trans (h : Fin 1) (s : ℕ) (a : Unit) (s' : ℕ) :
    (geomMDP.trans h s a s').toReal = ⟪geomFeature s a s', (fun _ => !₂[1]) h⟫_ℝ := by
  simp [geomMDP, halfGeometric_toReal, geomFeature, PiLp.inner_apply]

example : IsLinearMixtureMDP 1 1 geomMDP :=
  ⟨geomFeature, fun _ => !₂[1], geomFeature_admissible,
    fun _ => by simp [EuclideanSpace.norm_eq], geomMDP_trans⟩

/-- The probability of the state `0`, from `linear_mixture_moments`: `⟪φ_V, θ⟫ = 2⁻¹` for the
indicator `V` of `0`, the only state the series `φ_V` charges. -/
example : (geomMDP.trans 0 5 ()).expect (fun n => if n = 0 then 1 else 0) = 1 / 2 := by
  have hV : ∃ C, ∀ n : ℕ, |(fun n => if n = 0 then (1 : ℝ) else 0) n| ≤ C :=
    ⟨1, fun n => by by_cases hn : n = 0 <;> simp [hn]⟩
  obtain ⟨⟨-, -, h1, h2⟩, -⟩ :=
    linear_mixture_moments geomFeature_admissible geomMDP_trans hV 0 5 ()
  rw [h1, h2, valueFeature, tsum_eq_single 0 fun n hn => by simp [hn]]
  simp [geomFeature, PiLp.inner_apply]

/-! ### A discounted process -/

/-- Discount `1 / 2`, reward `1` and the Dirac kernel on one state. -/
noncomputable def oneStateDiscounted : CountableDiscountedMDP Unit Unit where
  discount := 1 / 2
  discount_mem_Ico := ⟨by norm_num, by norm_num⟩
  reward _ _ := 1
  reward_mem_Icc _ _ := ⟨zero_le_one, le_rfl⟩
  trans _ _ := PMF.pure ()

example : IsDiscountedLinearMixtureMDP 1 1 oneStateDiscounted := by
  refine ⟨fun _ _ _ => !₂[1], !₂[1], fun V hV s a => ⟨(hasSum_fintype _).summable, ?_⟩,
    by simp [EuclideanSpace.norm_eq], fun s a s' => by
      simp [oneStateDiscounted, PMF.pure_apply, EuclideanSpace.norm_eq]⟩
  simp [valueFeature, EuclideanSpace.norm_eq, abs_of_nonneg (hV ()).1, (hV ()).2]

/-! ### Boundary cases -/

/-- Features `(1)` at both states: `φ_1(s, a) = (2)`, of norm `2`. -/
example : ¬ IsAdmissibleFeatureMap fun (_ : Bool) (_ : Unit) (_ : Bool) =>
    (!₂[1] : EuclideanSpace ℝ (Fin 1)) := by
  intro h
  have := (h (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) true ()).2
  simp [valueFeature, tsum_fintype, EuclideanSpace.norm_eq] at this

/-- No `1 / 2`-bounded linear mixture MDP has a state, an action and a stage. -/
example (d : ℕ) (M : CountableEpisodicMDP Bool Unit 1) : ¬ IsLinearMixtureMDP d (1 / 2) M :=
  fun hM => by linarith [one_le_of_isLinearMixtureMDP hM 0]

end Cslib.Algorithms.Lean.MarkovDecision.LinearMixtureMDPTest
