/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SurvivingPassengerFixation

/-! Tests for the fixation probability of the `k`-th surviving passenger mutation.

* The eventual fraction beside a real number `z` of other cells: `z = 0` gives the point mass at
  one, natural `z` gives `fractionLaw`, and `z = 2`, `δ = 1/2` gives `P(x ≤ 1/2) = 7/16`.
* The law of `x_1` for `u = 1`: with `δ = e^(-2)` it fixes with probability `1/3`, its
  distribution function is `1/2` at `1 / (1 + e^(-1))`, which is its median; with
  `δ = e^(-1/2)` it fixes with probability `2/3` and its median is `1`.
* The main theorem applies with `b = 2`, `d = 1`, `u = 1` and `k = 2`, where the fixation
  probability is `(1 / (1 + log 2)) ^ 2`.
* A non-vacuity witness for the fixation clause: on the noise `ω₁`, in which the founder's second
  daughter dies and every other cell divides, the founder's lineage survives and, from time
  `2 τ` on, every living cell descends from the founder's first daughter, born at time `τ`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open Domains.Biology.CancerGenomics.SurvivingPassengerFixation
open Domains.Biology.CancerGenomics.BirthDeathTumourTree
open scoped unitInterval

namespace DomainsTest.Biology.CancerGenomics.SurvivingPassengerFixation

/-! ### The eventual fraction beside a real number of other cells -/

-- No other cell: the passenger fixes.
example (δ : ℝ) : fractionKernel δ 0 = Measure.dirac 1 := by
  simp [fractionKernel_apply]

-- Two other cells: the law of the eventual fraction of the dependency.
example (δ : ℝ) :
    fractionKernel δ 2 = Domains.Biology.CancerGenomics.PassengerMutationFraction.fractionLaw 2 δ :=
  mod_cast fractionKernel_natCast δ 2

-- `z = 2`, `δ = 1/2`: `P(x ≤ 1/2) = 1 - (3/4)^2 = 7/16`.
example : (fractionKernel (1 / 2) 2).real (Iic (1 / 2)) = 7 / 16 := by
  rw [measureReal_def, fractionKernel_Iic (by norm_num) (by constructor <;> norm_num)
    (by constructor <;> norm_num), Real.rpow_two, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-! ### The law of the eventual fraction of the first surviving passenger -/

private lemma exp_neg_two_mem : Real.exp (-2) ∈ Ioo 0 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩

private lemma exp_neg_two_eq : Real.exp (-2) = Real.exp (-1) ^ 2 := by
  rw [← Real.exp_nat_mul]
  norm_num

-- `u = 1`, `δ = e^(-2)`: the first surviving passenger fixes with probability
-- `1 / (1 - log δ) = 1/3`.
example : (kthFractionLaw 1 1 (Real.exp (-2))).real {1} = 1 / 3 := by
  rw [kthFractionLaw_real_singleton_one_eq le_rfl one_pos
    ⟨exp_neg_two_mem.1, exp_neg_two_mem.2.le⟩, Real.log_exp]
  norm_num

-- At `α = 1 / (1 + e^(-1))`, `1 - α (1 - δ) = e^(-1)` and `P(x_1 ≤ α) = 1 - 1/2 = 1/2`.
example : (kthFractionLaw 1 1 (Real.exp (-2))).real (Iic (1 / (1 + Real.exp (-1)))) = 1 / 2 := by
  have he : 0 < Real.exp (-1) := Real.exp_pos _
  have hq : 1 - 1 / (1 + Real.exp (-1)) * (1 - Real.exp (-2)) = Real.exp (-1) := by
    rw [exp_neg_two_eq]
    field_simp
    ring
  rw [kthFractionLaw_real_Iic_eq le_rfl one_pos ⟨exp_neg_two_mem.1, exp_neg_two_mem.2.le⟩
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩, hq, Real.log_exp]
  norm_num

-- Its median is `(1 - e^(-1)) / (1 - e^(-2)) = 1 / (1 + e^(-1))`, below one.
example : IsMedian (kthFractionLaw 1 1 (Real.exp (-2))) (1 / (1 + Real.exp (-1))) := by
  have he : 0 < Real.exp (-1) := Real.exp_pos _
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hden : 1 - Real.exp (-1) ^ 2 ≠ 0 := by nlinarith
  have h : (1 - Real.exp (1 * (1 - 2 ^ (1 / ((1 : ℕ) : ℝ))))) / (1 - Real.exp (-2)) =
      1 / (1 + Real.exp (-1)) := by
    rw [Nat.cast_one, div_one, Real.rpow_one, exp_neg_two_eq,
      div_eq_div_iff hden (by positivity)]
    norm_num
    ring
  rw [isMedian_kthFractionLaw_iff le_rfl one_pos exp_neg_two_mem, h,
    min_eq_right ((div_le_one (by positivity)).mpr (by linarith))]

-- `u = 1`, `δ = e^(-1/2)`: the first surviving passenger fixes with probability `2/3`.
example : (kthFractionLaw 1 1 (Real.exp (-1 / 2))).real {1} = 2 / 3 := by
  rw [kthFractionLaw_real_singleton_one_eq le_rfl one_pos
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by norm_num)⟩, Real.log_exp]
  norm_num

-- As the fixation probability exceeds `1/2`, the median is `1`.
example : IsMedian (kthFractionLaw 1 1 (Real.exp (-1 / 2))) 1 := by
  have h1 : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rw [isMedian_kthFractionLaw_iff le_rfl one_pos ⟨Real.exp_pos _, h1⟩, Nat.cast_one, div_one,
    Real.rpow_one]
  refine (min_eq_left ?_).symm
  rw [one_le_div₀ (sub_pos.mpr h1)]
  have : Real.exp (1 * (1 - 2)) ≤ Real.exp (-1 / 2) := Real.exp_le_exp.mpr (by norm_num)
  linarith

/-! ### The main theorem -/

-- Its hypotheses hold for `b = 2`, `d = 1`, `u = 1`, `k = 2`, where `δ = 1/2` and the
-- fixation probability is `(1 / (1 - log (1/2))) ^ 2 = (1 / (1 + log 2)) ^ 2`.
example : (kthFractionLaw 2 1 (1 / 2)).real {1} = (1 / (1 + Real.log 2)) ^ 2 := by
  have h := fixation_kth_surviving_passenger (b := 2) (d := 1) (u := 1) (k := 2) one_pos
    one_lt_two one_pos (by norm_num)
  obtain ⟨-, -, -, -, -, -, h1, h2, -⟩ := h
  rw [h1, h2, one_div (2 : ℝ), Real.log_inv, sub_neg_eq_add]

/-! ### A non-vacuity witness for the fixation clause -/

/-- The noise in which every potential cell has clock coordinate `1/2` and no new mutation, and
divides, except the second daughter `(0, [true])` of the founder, which dies. -/
noncomputable def ω₁ : Noise := fun c ↦
  (⟨1 / 2, by norm_num, by norm_num⟩, if c = (0, [true]) then 1 else 0, 0)

theorem lifetime_ω₁ (b d : ℝ) (c : Cell) : lifetime b d ω₁ c = Real.log 2 / (b + d) := by
  simp [lifetime, ω₁, Real.log_inv]

theorem birthTime_ω₁ (b d : ℝ) (i : ℕ) (p : List Bool) :
    birthTime b d ω₁ i p = p.length * (Real.log 2 / (b + d)) := by
  induction p with
  | nil => simp [birthTime]
  | cons x p ih =>
    simp only [birthTime, ih, lifetime_ω₁, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

theorem divides_ω₁ {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (c : Cell) :
    Divides b d ω₁ c ↔ c ≠ (0, [true]) := by
  have h0 : (0 : ℝ) < b / (b + d) := by positivity
  have h1 : b / (b + d) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  by_cases hc : c = (0, [true])
  · simp [Divides, ω₁, hc, h1]
  · simp [Divides, ω₁, hc, h0]

theorem lt_of_isBorn_ω₁ {N₀ : ℕ} {b d : ℝ} {i : ℕ} :
    ∀ {p : List Bool}, IsBorn N₀ b d ω₁ i p → i < N₀
  | [], h => h
  | _ :: _, h => lt_of_isBorn_ω₁ h.1

theorem isBorn_replicate_ω₁ {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) :
    ∀ n : ℕ, IsBorn 1 b d ω₁ 0 (List.replicate n false)
  | 0 => Nat.zero_lt_one
  | n + 1 => ⟨isBorn_replicate_ω₁ hb hd n, (divides_ω₁ hb hd _).mpr fun h ↦ by
      have h' := congrArg (fun c : Cell ↦ true ∈ c.2) h
      simp at h'⟩

theorem not_isBorn_append_true_ω₁ {N₀ : ℕ} {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) :
    ∀ q : List Bool, q ≠ [] → ¬ IsBorn N₀ b d ω₁ 0 (q ++ [true])
  | [], h => absurd rfl h
  | [_], _ => fun h ↦ (divides_ω₁ hb hd _).mp h.2 rfl
  | _ :: y :: q, _ => fun h ↦ not_isBorn_append_true_ω₁ hb hd (y :: q) (List.cons_ne_nil _ _) h.1

-- The founder's lineage has living cells at all times `t ≥ 0`, hence at arbitrarily late times.
theorem frequently_alive_founder_ω₁ {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) :
    ∃ᶠ t in atTop, ∃ e, IsAlive 1 b d ω₁ t e ∧ IsDescendant (0, []) e := by
  have hτ : 0 < Real.log 2 / (b + d) := div_pos (Real.log_pos one_lt_two) (by linarith)
  refine Eventually.frequently ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hn := Nat.floor_le (div_nonneg ht hτ.le)
  have hn' := Nat.lt_floor_add_one (t / (Real.log 2 / (b + d)))
  refine ⟨(0, List.replicate ⌊t / (Real.log 2 / (b + d))⌋₊ false),
    ⟨⟨isBorn_replicate_ω₁ hb hd _, ?_⟩, ?_⟩, rfl, List.nil_suffix⟩
  · rw [birthTime_ω₁, List.length_replicate]
    exact (le_div_iff₀ hτ).mp hn
  · rw [birthTime_ω₁, lifetime_ω₁, List.length_replicate]
    have := (div_lt_iff₀ hτ).mp hn'
    linarith

-- From time `2 τ` on, every living cell descends from the founder's first daughter.
theorem eventually_descends_ω₁ {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) :
    ∀ᶠ t in atTop, ∀ e, IsAlive 1 b d ω₁ t e → IsDescendant (0, [false]) e := by
  have hτ : 0 < Real.log 2 / (b + d) := div_pos (Real.log_pos one_lt_two) (by linarith)
  filter_upwards [eventually_ge_atTop (2 * (Real.log 2 / (b + d)))] with t ht
  rintro ⟨i, p⟩ ⟨⟨hborn, -⟩, hlt⟩
  obtain rfl : i = 0 := Nat.lt_one_iff.mp (lt_of_isBorn_ω₁ hborn)
  rw [birthTime_ω₁, lifetime_ω₁] at hlt
  have hlen : 2 ≤ p.length := by
    by_contra h
    have h1 : (p.length : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp (not_le.mp h)
    nlinarith
  rcases List.eq_nil_or_concat p with rfl | ⟨q, y, rfl⟩
  · simp at hlen
  rw [List.concat_eq_append] at hborn hlen ⊢
  cases y
  · exact ⟨rfl, List.suffix_append q [false]⟩
  · exfalso
    refine not_isBorn_append_true_ω₁ hb hd q ?_ hborn
    rintro rfl
    simp at hlen

-- The fixation clause of the main theorem applies to the founder and its first daughter.
example : ∀ᶠ t in atTop, ∀ e, IsAlive 1 2 1 ω₁ t e → IsDescendant (0, []) e := by
  have h := fixation_kth_surviving_passenger (b := 2) (d := 1) (u := 1) (k := 1) one_pos
    one_lt_two one_pos le_rfl
  obtain ⟨-, -, -, -, -, -, -, -, hfix, -⟩ := h
  refine hfix ω₁ (0, []) (0, [false]) ?_ (frequently_alive_founder_ω₁ two_pos one_pos.le)
    (eventually_descends_ω₁ two_pos one_pos.le)
  rw [birthTime_ω₁, birthTime_ω₁]
  simp only [List.length_nil, List.length_singleton, Nat.cast_zero, Nat.cast_one, zero_mul,
    one_mul]
  exact div_pos (Real.log_pos one_lt_two) (by norm_num)

end DomainsTest.Biology.CancerGenomics.SurvivingPassengerFixation
