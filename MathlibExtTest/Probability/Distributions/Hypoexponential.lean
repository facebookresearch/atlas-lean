/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Hypoexponential
import Mathlib.Tactic.NormNum

/-!
# Tests for sums of independent exponential variables with distinct rates

Explicit occupancy probabilities for one and two phases with rates `1, 2, 3`, the two-phase
density, the Armitage–Doll bound, and a product-measure witness of the hypotheses of the
probabilistic theorems.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real

namespace MathlibExtTest.Probability.Distributions.Hypoexponential

/-- Rates `u i = i + 1`, that is `1, 2, 3, …`. -/
noncomputable def u : ℕ → ℝ := fun i ↦ (i : ℝ) + 1

lemma u_injOn (n : ℕ) : Set.InjOn u (range n : Set ℕ) := fun i _ j _ h ↦ by
  simpa [u] using h

lemma u_pos (i : ℕ) : 0 < u i := by
  unfold u
  positivity

/-- With no completed step, the occupancy probability is the survival `e^{-u_0 t}`. -/
example (v : ℕ → ℝ) (t : ℝ) : hypoexpOccupancy v 0 t = exp (-(v 0 * t)) := by
  simp [hypoexpOccupancy]

/-- One step with rates `1, 2`: `p_1(t) = e^{-t} - e^{-2t}`. -/
lemma hypoexpOccupancy_u_one (t : ℝ) : hypoexpOccupancy u 1 t = exp (-t) - exp (-(2 * t)) := by
  have h0 : (range 2).erase 0 = {1} := by decide
  have h1 : (range 2).erase 1 = {0} := by decide
  simp [hypoexpOccupancy, sum_range_succ, h0, h1, u]
  norm_num
  ring

/-- Two steps with rates `1, 2, 3`: `p_2(t) = e^{-t} - 2 e^{-2t} + e^{-3t}`, that is
`e^{-t} (1 - e^{-t})^2`. -/
example (t : ℝ) : hypoexpOccupancy u 2 t = exp (-t) * (1 - exp (-t)) ^ 2 := by
  have h0 : (range 3).erase 0 = {1, 2} := by decide
  have h1 : (range 3).erase 1 = {0, 2} := by decide
  have h2 : (range 3).erase 2 = {0, 1} := by decide
  have e2 : exp (-(2 * t)) = exp (-t) ^ 2 := by rw [← exp_nat_mul]; ring_nf
  have e3 : exp (-(3 * t)) = exp (-t) ^ 3 := by rw [← exp_nat_mul]; ring_nf
  have hp : hypoexpOccupancy u 2 t = exp (-t) - 2 * exp (-(2 * t)) + exp (-(3 * t)) := by
    simp [hypoexpOccupancy, sum_range_succ, prod_range_succ, h0, h1, h2, u]
    norm_num
    ring
  rw [hp, e2, e3]
  ring

/-- The two-phase density with rates `1, 2` is `2 e^{-x} - 2 e^{-2x}` at `x ≥ 0`. -/
example {x : ℝ} (hx : 0 ≤ x) : hypoexpPDFReal u 2 x = 2 * exp (-x) - 2 * exp (-(2 * x)) := by
  have h0 : (range 2).erase 0 = {1} := by decide
  have h1 : (range 2).erase 1 = {0} := by decide
  simp [hypoexpPDFReal, hx, hypoexpCoeff, sum_range_succ, h0, h1, u]
  norm_num
  ring

/-- The density vanishes on the negative half-line. -/
example : hypoexpPDFReal u 2 (-1) = 0 := hypoexpPDFReal_of_neg u 2 (by norm_num)

/-- `f_{l+1}(t) = u_l p_l(t)` for rates `1, 2` at `l = 1`. -/
example {t : ℝ} (ht : 0 ≤ t) : hypoexpPDFReal u 2 t = 2 * hypoexpOccupancy u 1 t := by
  have h := hypoexpPDFReal_succ_eq_mul_hypoexpOccupancy u 1 ht
  norm_num [u] at h
  exact h

/-- Armitage–Doll for one step with rates `1, 2` (so `m = 2`): `0 ≤ t - p_1(t) ≤ 2 t²`. -/
example {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t - hypoexpOccupancy u 1 t ∧ t - hypoexpOccupancy u 1 t ≤ 2 * t ^ 2 := by
  obtain ⟨h0, h1, -⟩ := hypoexpOccupancy_armitageDoll u 1 (u_injOn 2) (m := 2)
    (fun i hi ↦ ⟨(u_pos i).le, by interval_cases i <;> norm_num [u]⟩) ht
  norm_num [u] at h0 h1
  exact ⟨by linarith, by linarith⟩

/-- The small-rate asymptotic `p_1(t) = u_0 t + O(‖u‖²)` at `t = 1`. -/
example : (fun v : Fin 2 → ℝ ↦
        (∏ i ∈ range 1, (fun i : ℕ ↦ if h : i < 2 then v ⟨i, h⟩ else 0) i) * 1 ^ 1 /
            (1 : ℕ).factorial -
          hypoexpOccupancy (fun i : ℕ ↦ if h : i < 2 then v ⟨i, h⟩ else 0) 1 1)
      =O[nhdsWithin 0 {v | (∀ i, 0 ≤ v i) ∧ Function.Injective v}] fun v ↦ ‖v‖ ^ 2 :=
  isBigO_hypoexpOccupancy_sub 1 zero_le_one

/-! ### A product-measure witness -/

/-- Two independent exponential coordinates of rates `1` and `2`. -/
noncomputable def P2 : Measure (Fin 2 → ℝ) :=
  Measure.pi fun i : Fin 2 ↦ expMeasure (u i)

/-- The coordinates, extended by `0` beyond index `1`. -/
noncomputable def W2 : ℕ → (Fin 2 → ℝ) → ℝ :=
  fun i ω ↦ if h : i < 2 then ω ⟨i, h⟩ else 0

instance : IsProbabilityMeasure P2 := by
  have : ∀ i : Fin 2, IsProbabilityMeasure (expMeasure (u i)) := fun i ↦
    isProbabilityMeasure_expMeasure (u_pos i)
  unfold P2
  infer_instance

lemma iIndepFun_W2 : iIndepFun (fun i : Fin 2 ↦ W2 i) P2 := by
  have : ∀ i : Fin 2, IsProbabilityMeasure (expMeasure (u i)) := fun i ↦
    isProbabilityMeasure_expMeasure (u_pos i)
  have h := iIndepFun_pi (μ := fun i : Fin 2 ↦ expMeasure (u i)) (X := fun _ x ↦ x)
    fun _ ↦ aemeasurable_id
  convert h using 2 with i
  · funext ω
    simp [W2, i.isLt]
  · rfl

lemma hasLaw_W2 (i : ℕ) (hi : i < 2) : HasLaw (W2 i) (expMeasure (u i)) P2 := by
  have : ∀ i : Fin 2, IsProbabilityMeasure (expMeasure (u i)) := fun i ↦
    isProbabilityMeasure_expMeasure (u_pos i)
  have hW : W2 i = Function.eval (⟨i, hi⟩ : Fin 2) := by
    funext ω
    simp [W2, hi]
  rw [hW]
  exact (measurePreserving_eval (fun i : Fin 2 ↦ expMeasure (u i)) ⟨i, hi⟩).hasLaw

/-- The hypotheses of `hasLaw_sum_hypoexpMeasure` are satisfiable: the sum of two independent
exponential coordinates of rates `1, 2` has the hypoexponential law. -/
example : HasLaw (∑ i ∈ range 2, W2 i) (hypoexpMeasure u 2) P2 :=
  hasLaw_sum_hypoexpMeasure iIndepFun_W2 (by norm_num) (fun i hi ↦ hasLaw_W2 i hi)
    (fun i _ ↦ u_pos i) (u_injOn 2)

/-- For independent exponential coordinates of rates `1, 2`, the walk is in phase `1` at time
`t ≥ 0` with probability `e^{-t} - e^{-2t}`. -/
example {t : ℝ} (ht : 0 ≤ t) :
    P2 {ω | ∑ i ∈ range 1, W2 i ω ≤ t ∧ t < ∑ i ∈ range 2, W2 i ω} =
      ENNReal.ofReal (exp (-t) - exp (-(2 * t))) := by
  rw [measure_sum_le_lt_sum_eq_hypoexpOccupancy iIndepFun_W2 (fun i hi ↦ hasLaw_W2 i hi)
    (fun i _ ↦ u_pos i) (u_injOn 2) ht, hypoexpOccupancy_u_one]

end MathlibExtTest.Probability.Distributions.Hypoexponential
