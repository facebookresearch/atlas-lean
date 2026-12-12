/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChainTimeReversal
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum

@[expose] public section

open Matrix ProbabilityTheory

namespace MathlibExtTest.Probability.MarkovChainTimeReversal

/-- Reversed entries for the reversible two-state chain
`P = [[1/2, 1/2], [1/4, 3/4]]`, `π = (1/3, 2/3)`: `P* 0 1 = π 1 * P 1 0 / π 0
= (2/3 * 1/4) / (1/3) = 1/2 = P 0 1`. -/
example :
    (![![1 / 2, 1 / 2], ![1 / 4, 3 / 4]] : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
      ![1 / 3, 2 / 3] 1 * (![![1 / 2, 1 / 2], ![1 / 4, 3 / 4]] : Matrix (Fin 2) (Fin 2) ℝ) 1 0 /
        ![1 / 3, 2 / 3] 0 := by
  norm_num

/-- Guard: without stationarity the reversed formula need not be stochastic.
For `P = [[1, 0], [1, 0]]` and `π = (1/2, 1/2)` (not stationary), the reversed
row `0` sums to `2` and row `1` sums to `0`. -/
example :
    (∑ j, ![1 / 2, 1 / 2] j * (![![1, 0], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℝ) j 0 /
        ![1 / 2, 1 / 2] 0) = 2 ∧
      (∑ j, ![1 / 2, 1 / 2] j * (![![1, 0], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℝ) j 1 /
        ![1 / 2, 1 / 2] 1) = 0 := by
  constructor <;> norm_num [Fin.sum_univ_two]

/-! ### Focused applications of the public time-reversal theorems -/

/-- The reversible two-state transition matrix used above. -/
noncomputable def P2 : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1 / 2, 1 / 2], ![1 / 4, 3 / 4]]

/-- Its stationary distribution. -/
noncomputable def pi2 : Fin 2 → ℝ := ![1 / 3, 2 / 3]

theorem P2_rowStochastic : P2 ∈ rowStochastic ℝ (Fin 2) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [P2]
  · fin_cases i <;> norm_num [P2, Fin.sum_univ_two]

theorem pi2_pos_sum : (∀ i, 0 < pi2 i) ∧ ∑ i, pi2 i = 1 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [pi2]
  · norm_num [pi2, Fin.sum_univ_two]

theorem pi2_stationary : pi2 ᵥ* P2 = pi2 := by
  funext j
  fin_cases j <;> norm_num [pi2, P2, vecMul, dotProduct, Fin.sum_univ_two]

theorem pi2_detailedBalance : ∀ i j, pi2 i * P2 i j = pi2 j * P2 j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [pi2, P2]

/-- The full-support theorem identifies the reversed matrix with `P2` from
detailed balance. -/
example : Matrix.of (fun i j => pi2 j * P2 j i / pi2 i) = P2 :=
  (timeReversal_of_vecMul_eq_self_of_pos P2_rowStochastic pi2_pos_sum
    pi2_stationary).2.mpr pi2_detailedBalance

/-- The matrix detailed-balance glue theorem, applied in the forward
direction. -/
example : IsDetailedBalance pi2 P2 :=
  (timeReversal_eq_self_iff_isDetailedBalance P2_rowStochastic pi2_pos_sum
    pi2_stationary).mp
    ((timeReversal_of_vecMul_eq_self_of_pos P2_rowStochastic pi2_pos_sum
      pi2_stationary).2.mpr pi2_detailedBalance)

/-- The same two-state chain in the `StochasticMatrix` API. -/
noncomputable def PSM : StochasticMatrix 1 where
  prob := fun i j => P2 i j
  nonneg := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [P2]
  row_sum := by
    intro i
    fin_cases i <;> rw [Fin.sum_univ_two] <;> norm_num [P2]

/-- The same stationary distribution in the `StochasticMatrix` API. -/
noncomputable def piSM : StochasticMatrix.Distribution 1 where
  val := pi2
  nonneg := fun i => le_of_lt (pi2_pos_sum.1 i)
  sum_one := pi2_pos_sum.2

theorem PSM_stationary : PSM.IsStationary piSM := by
  intro j
  fin_cases j <;> rw [Fin.sum_univ_two] <;> norm_num [PSM, piSM, pi2, P2]

theorem PSM_detailedBalance : PSM.DetailedBalance piSM := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [PSM, piSM, pi2, P2]

theorem piSM_pos : ∀ i, 0 < piSM.val i := by
  intro i
  fin_cases i <;> norm_num [piSM, pi2]

/-- The `StochasticMatrix` glue theorem produces the same reversal identity. -/
example :
    Matrix.of (fun i j => piSM.val j * PSM.prob j i / piSM.val i) =
      Matrix.of PSM.prob :=
  (PSM.timeReversal_eq_iff_detailedBalance piSM PSM_stationary piSM_pos).mpr
    PSM_detailedBalance

/-- Stationarity in the `StochasticMatrix` API is the fixed-point equation of `Matrix.of P.prob`. -/
example : piSM.val ᵥ* Matrix.of PSM.prob = piSM.val :=
  StochasticMatrix.isStationary_iff.1 PSM_stationary

/-- The two-state chain has exactly one stationary distribution, checked in matrix form: a vector
of total mass `1` fixed by `P2` is `(1/3, 2/3)`. -/
example : ∃! π : StochasticMatrix.Distribution 1, PSM.IsStationary π := by
  refine StochasticMatrix.existsUnique_isStationary_iff.2
    ⟨pi2, ⟨fun i => le_of_lt (pi2_pos_sum.1 i), pi2_pos_sum.2, pi2_stationary⟩, ?_⟩
  rintro w ⟨-, hw1, hw⟩
  have h0 := congrFun hw 0
  norm_num [vecMul, dotProduct, Fin.sum_univ_succ, PSM, P2] at h0 hw1
  funext i
  fin_cases i <;> norm_num [pi2] <;> linarith

/-- A distribution on three states whose third state has zero mass. -/
noncomputable def pi0 : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]

/-- The reversal of the identity chain on the support of `pi0`, with an
arbitrary uniform stochastic row at the zero-mass state. -/
noncomputable def Pstar0 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 0, 0], ![0, 1, 0], ![1 / 3, 1 / 3, 1 / 3]]

theorem pi0_prob : (∀ i, 0 ≤ pi0 i) ∧ ∑ i, pi0 i = 1 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [pi0]
  · norm_num [pi0, Fin.sum_univ_three]

/-- The general-support theorem handles the zero-mass state and its arbitrary
off-support row: `Pstar0` is row-stochastic and closed on the support of
`pi0`. -/
example :
    Pstar0 ∈ rowStochastic ℝ (Fin 3) ∧
      (∀ i j, pi0 i ≠ 0 → Pstar0 i j ≠ 0 → pi0 j ≠ 0) := by
  have hsupp : ∀ i j, pi0 i ≠ 0 →
      Pstar0 i j = pi0 j * (1 : Matrix (Fin 3) (Fin 3) ℝ) j i / pi0 i := by
    intro i j hi
    fin_cases i
    · fin_cases j <;> norm_num [pi0, Pstar0, Matrix.one_apply]
    · fin_cases j <;> norm_num [pi0, Pstar0, Matrix.one_apply]
    · norm_num [pi0] at hi
  have hoff : ∀ i, pi0 i = 0 →
      (∀ j, 0 ≤ Pstar0 i j) ∧ ∑ j, Pstar0 i j = 1 := by
    intro i hi
    fin_cases i
    · norm_num [pi0] at hi
    · norm_num [pi0] at hi
    · refine ⟨fun j => ?_, ?_⟩
      · fin_cases j <;> norm_num [Pstar0]
      · norm_num [Pstar0, Fin.sum_univ_three]
  obtain ⟨hstoch, hclosed, -⟩ := timeReversal_of_vecMul_eq_self
    (one_mem (Matrix.rowStochastic ℝ (Fin 3))) pi0_prob
    (Matrix.vecMul_one pi0) hsupp hoff
  exact ⟨hstoch, hclosed⟩

/-! ### Matrix form, adjoint and conditional law -/

example : Matrix.of (fun i j => pi2 j * P2 j i / pi2 i) = (diagonal pi2)⁻¹ * P2ᵀ * diagonal pi2 :=
  timeReversal_eq_inv_diagonal_mul (fun i => (pi2_pos_sum.1 i).ne') P2

/-- The reversible chain `P2` is its own adjoint for the inner product weighted by `pi2`. -/
example (x y : Fin 2 → ℝ) :
    (P2 *ᵥ x) ⬝ᵥ (diagonal pi2 *ᵥ y) = x ⬝ᵥ (diagonal pi2 *ᵥ (P2 *ᵥ y)) :=
  (adjoint_iff_eq_timeReversal (fun i => (pi2_pos_sum.1 i).ne') P2 P2).2
    ((timeReversal_of_vecMul_eq_self_of_pos P2_rowStochastic pi2_pos_sum
      pi2_stationary).2.2 pi2_detailedBalance).symm x y

/-- The cycle `0 → 1 → 2 → 0`. -/
def C3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => if j = i + 1 then 1 else 0

/-- The uniform vector on three states. -/
noncomputable def u3 : Fin 3 → ℝ := fun _ => 1 / 3

/-- The uniform vector is fixed by the reversal of the cycle. -/
example : u3 ᵥ* Matrix.of (fun i j => u3 j * C3 j i / u3 i) = u3 :=
  vecMul_timeReversal (fun _ => by norm_num [u3]) fun i => by
    fin_cases i <;> simp [C3]

/-- Negative witness: the cycle is not self-adjoint for the uniform weights, as
`u3 0 * C3 0 1 = 1 / 3` and `u3 1 * C3 1 0 = 0`. -/
example : ¬ ∀ x y : Fin 3 → ℝ,
    (C3 *ᵥ x) ⬝ᵥ (diagonal u3 *ᵥ y) = x ⬝ᵥ (diagonal u3 *ᵥ (C3 *ᵥ y)) := by
  rw [selfAdjoint_iff_detailedBalance fun _ => by norm_num [u3]]
  intro h
  have h01 := h 0 1
  norm_num [u3, C3] at h01

/-- The measure on pairs of states with mass `pi2 a * P2 a b` at `(a, b)`. -/
noncomputable def law2 : MeasureTheory.Measure (Fin 2 × Fin 2) :=
  .sum fun ab => ENNReal.ofReal (pi2 ab.1 * P2 ab.1 ab.2) • MeasureTheory.Measure.dirac ab

/-- Under `law2`, the first state is `1` given that the second is `0` with probability
`pi2 1 * P2 1 0 / pi2 0`. -/
example : (law2[Prod.fst ⁻¹' {1} | Prod.snd ⁻¹' {0}]).toReal = pi2 1 * P2 1 0 / pi2 0 := by
  refine cond_preimage_eq_timeReversal pi2_pos_sum.1
    (fun i j => (mem_rowStochastic_iff_sum.1 P2_rowStochastic).1 i j) pi2_stationary
    (fun a => (measurableSet_singleton a).preimage measurable_fst)
    (fun b => (measurableSet_singleton b).preimage measurable_snd) (fun a b => ?_) 1 0
  rw [show Prod.fst ⁻¹' {a} ∩ Prod.snd ⁻¹' {b} = {(a, b)} by ext ⟨c, d⟩; simp, law2,
    MeasureTheory.Measure.sum_apply _ (measurableSet_singleton _), tsum_fintype,
    Finset.sum_eq_single (a, b) (fun ab _ hab => ?_) (by simp)]
  · simp
  · simp [MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton _), hab]

end MathlibExtTest.Probability.MarkovChainTimeReversal
