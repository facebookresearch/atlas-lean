/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticApproximation.Boundedness

/-!
# Tests for almost-sure boundedness of asynchronous stochastic approximation

* `tB2_no_growth_weights`: the counterexample model's map admits no growth
  weights with `0 ≤ β < 1`, derived by applying `ae_bounded_of_growth` to its
  components; any drift between the counterexample's hypothesis forms and
  Theorem 1's fails to elaborate here;
* `tB5a_exists_ge`, `tB5b_le`, `tB5c_boxRadius_two`: the deterministic
  box-radius lemmas on concrete running maxima.
-/

@[expose] public section

namespace Cslib.MachineLearning.BoundednessTests

open MeasureTheory Filter Topology

open Cslib.MachineLearning.StochasticApproximation.AsyncIteration

open Cslib.MachineLearning.StochasticApproximation.ScaledIterate

open Cslib.MachineLearning.StochasticApproximation.Boundedness

variable {Ω ι : Type*}

/-- The counterexample map admits no positive weights, `0 ≤ β < 1` and `D`
satisfying Assumption 6: Theorem 1 applied to its components would bound the
iterates almost surely, contradicting the example. -/
theorem tB2_no_growth_weights {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) [Finite ι] [Nonempty ι] :
    ∃ F : (ι → ℝ) → ι → ℝ, ¬∃ (v : ι → ℝ) (β D : ℝ), (∀ i, 0 < v i) ∧ 0 ≤ β ∧ β < 1 ∧
      ∀ y, weightedMaxNorm v (F y) ≤ β * weightedMaxNorm v y + D := by
  obtain ⟨F, α, w, τ, x, hx, hτ_le, -, hx0, hw_meas, hα_adapted, hτ_meas, hF_meas,
    hw, hα01, hα_div, hα_sq, -, -, hNotBdd⟩ :=
    exists_isAsyncIteration_not_ae_bounded (ι := ι) μ ℱ
  exact ⟨F, fun ⟨v, β, D, hv, hβ, hβ1, hF⟩ =>
    hNotBdd (ae_bounded_of_growth (A := 0) (B := 0) (C := 2) hx hτ_le hx0 hw_meas
      hα_adapted hτ_meas hF_meas hw hα01 hα_div hα_sq hv hβ hβ1 hF)⟩

/-- The jump sequence `1 / 2, 3 / 2, 5, 5, …` as a running maximum. -/
noncomputable def jumpM : ℕ → ℝ
  | 0 => 1 / 2
  | 1 => 3 / 2
  | _ + 2 => 5

/-- Lateness on concrete data: some `t₀ ≥ 0` has `t₀ ≤ G(t₀)` for `M t = t`. -/
theorem tB5a_exists_ge : ∃ t₀ : ℕ, 0 ≤ t₀ ∧ (t₀ : ℝ) ≤ boxRadius 1 1 (fun t => (t : ℝ)) t₀ := by
  have hM : ¬BddAbove (Set.range fun t : ℕ => (t : ℝ)) := by
    rintro ⟨K, hK⟩
    obtain ⟨n, hn⟩ := exists_nat_gt K
    exact (not_le_of_gt hn) (hK ⟨n, rfl⟩)
  exact exists_ge_le_boxRadius zero_lt_one zero_lt_one hM 0

/-- The box radius of the jump sequence at time `2`, for `G₀ = ε = 1`, is `8`. -/
theorem tB5c_boxRadius_two : boxRadius 1 1 jumpM 2 = 8 := by
  have j0 : jumpM 0 = 1 / 2 := rfl
  have j1 : jumpM (0 + 1) = 3 / 2 := rfl
  have j2 : jumpM (1 + 1) = 5 := rfl
  have c1 : (3 / 2 : ℝ) ≤ (1 + 1) * 1 := by norm_num
  have c2 : ¬ (5 : ℝ) ≤ (1 + 1) * 1 := by norm_num
  have h0 : boxRadius 1 1 jumpM 0 = 1 := by
    rw [boxRadius_zero, j0, max_eq_right (show (1 / 2 : ℝ) ≤ 1 by norm_num)]
  have h1 : boxRadius 1 1 jumpM 1 = 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, boxRadius_succ, h0, j1]
    simp only [c1, ite_true]
  have hS3 : sInf {k : ℕ | (5 : ℝ) ≤ 1 * (1 + 1) ^ k} = 3 := by
    apply le_antisymm
    · refine csInf_le ⟨0, fun b _ => Nat.zero_le b⟩ ?_
      show (5 : ℝ) ≤ 1 * (1 + 1) ^ (3 : ℕ)
      norm_num
    · refine le_csInf ⟨3, ?_⟩ ?_
      · show (5 : ℝ) ≤ 1 * (1 + 1) ^ (3 : ℕ)
        norm_num
      · intro k hk
        simp only [Set.mem_ofPred_eq] at hk
        by_contra hcon
        have hlt : k < 3 := not_le.mp hcon
        interval_cases k <;> norm_num at hk
  rw [show (2 : ℕ) = 1 + 1 from rfl, boxRadius_succ, h1, j2]
  simp only [c2, ite_false, hS3]
  norm_num

/-- The frozen box bounds the jump sequence by `(1 + 1) * G(2)` at every time. -/
theorem tB5b_le : ∀ t, jumpM t ≤ (1 + 1) * boxRadius 1 1 jumpM 2 := by
  have h5 : ∀ m, jumpM (m + 2) = 5 := fun m => rfl
  have hG : ∀ n, boxRadius 1 1 jumpM (2 + n) = boxRadius 1 1 jumpM 2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hidx : (2 + n) + 1 = (n + 1) + 2 := by omega
      have hle : jumpM ((2 + n) + 1) ≤ (1 + 1) * boxRadius 1 1 jumpM (2 + n) := by
        rw [hidx, h5, ih, tB5c_boxRadius_two]
        norm_num
      have hadd : 2 + (n + 1) = (2 + n) + 1 := by omega
      have hstep := boxRadius_succ_of_le (G₀ := 1) (ε := 1) (M := jumpM) hle
      rw [hadd, hstep, ih]
  exact fun t => le_one_add_mul_boxRadius_of_forall_eq zero_lt_one zero_lt_one hG t

#print axioms exists_ge_le_boxRadius

#print axioms le_one_add_mul_boxRadius_of_forall_eq

#print axioms ae_bddAbove_runMax

#print axioms ae_bounded_of_growth

#print axioms exists_isAsyncIteration_not_ae_bounded

end Cslib.MachineLearning.BoundednessTests
