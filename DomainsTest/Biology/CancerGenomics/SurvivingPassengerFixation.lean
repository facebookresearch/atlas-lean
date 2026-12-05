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
* A non-vacuity witness for the fixation clause, with a conclusion that does not hold at every
  time. Take `b > 0` and `d ≥ 0`, and the noise `ω₂`, in which every cell lives
  `τ = log 2 / (b + d)`, a cell whose last division choice is `true` dies and every other cell
  divides. The lineage of the founder's first daughter `(0, [false])`, born at time `τ`, has
  living cells at every time `t ≥ τ`; from time `3 τ` on, every living cell descends from her own
  first daughter `(0, [false, false])`, born at time `2 τ`; so the fixation clause gives that from
  some time on every living cell descends from `(0, [false])`, which fails at time `τ`, when her
  sister `(0, [true])` is alive.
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

/-- The noise in which every potential cell has clock coordinate `1/2`, no new mutation, and
division coordinate `1` if its last division choice is `true` (its list of choices starts with
`true`) and `0` otherwise. Every cell then lives `τ = log 2 / (b + d)` (`lifetime_ω₂`); for `b > 0`
and `d ≥ 0`, a cell whose last division choice is `true` dies at the end of its life and every
other cell divides (`divides_ω₂`). -/
noncomputable def ω₂ : Noise := fun c ↦
  (⟨1 / 2, by norm_num, by norm_num⟩, if c.2.head? = some true then 1 else 0, 0)

theorem lifetime_ω₂ (b d : ℝ) (c : Cell) : lifetime b d ω₂ c = Real.log 2 / (b + d) := by
  simp [lifetime, ω₂, Real.log_inv]

theorem birthTime_ω₂ (b d : ℝ) (i : ℕ) (p : List Bool) :
    birthTime b d ω₂ i p = p.length * (Real.log 2 / (b + d)) := by
  induction p with
  | nil => simp [birthTime]
  | cons x p ih =>
    simp only [birthTime, ih, lifetime_ω₂, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

theorem divides_ω₂ {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (c : Cell) :
    Divides b d ω₂ c ↔ c.2.head? ≠ some true := by
  have h0 : (0 : ℝ) < b / (b + d) := by positivity
  have h1 : b / (b + d) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  by_cases hc : c.2.head? = some true
  · simp [Divides, ω₂, hc, h1]
  · simp [Divides, ω₂, hc, h0]

-- A born cell descends from the founder `0`, and all its division choices but the last are
-- `false`.
theorem isBorn_ω₂ {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) {i : ℕ} :
    ∀ {p : List Bool}, IsBorn 1 b d ω₂ i p → i = 0 ∧ ∀ y ∈ p.tail, y = false
  | [], h => ⟨Nat.lt_one_iff.mp h, by simp⟩
  | _ :: p, h => by
    obtain ⟨hi, hp⟩ := isBorn_ω₂ hb hd h.1
    have hdiv := (divides_ω₂ hb hd _).mp h.2
    refine ⟨hi, fun y hy ↦ ?_⟩
    rcases p with _ | ⟨z, q⟩
    · simp at hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · cases y
        · rfl
        · exact absurd rfl hdiv
      · exact hp y hy

-- The cells of the spine `(0, [false, …, false])` are born.
theorem isBorn_replicate_ω₂ {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) :
    ∀ n : ℕ, IsBorn 1 b d ω₂ 0 (List.replicate n false)
  | 0 => Nat.zero_lt_one
  | n + 1 => ⟨isBorn_replicate_ω₂ hb hd n,
      (divides_ω₂ hb hd _).mpr (by cases n <;> simp [List.replicate_succ])⟩

-- The lineage of `(0, [false])` has living cells at every time `t ≥ τ`.
theorem alive_ω₂ {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (t : ℝ) (ht : Real.log 2 / (b + d) ≤ t) :
    ∃ e, IsAlive 1 b d ω₂ t e ∧ IsDescendant (0, [false]) e := by
  have hτ : 0 < Real.log 2 / (b + d) := div_pos (Real.log_pos one_lt_two) (by linarith)
  have hn := Nat.floor_le (div_nonneg (hτ.le.trans ht) hτ.le)
  have hn' := Nat.lt_floor_add_one (t / (Real.log 2 / (b + d)))
  have h1 : 1 ≤ ⌊t / (Real.log 2 / (b + d))⌋₊ :=
    Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hτ, one_mul]; exact ht)
  obtain ⟨m, hm⟩ : ∃ m, ⌊t / (Real.log 2 / (b + d))⌋₊ = m + 1 := ⟨_, (Nat.sub_add_cancel h1).symm⟩
  refine ⟨(0, List.replicate ⌊t / (Real.log 2 / (b + d))⌋₊ false),
    ⟨⟨isBorn_replicate_ω₂ hb hd _, ?_⟩, ?_⟩, rfl, ?_⟩
  · rw [birthTime_ω₂, List.length_replicate]
    exact (le_div_iff₀ hτ).mp hn
  · rw [birthTime_ω₂, lifetime_ω₂, List.length_replicate]
    have := (div_lt_iff₀ hτ).mp hn'
    linarith
  · rw [hm, List.replicate_succ']
    exact List.suffix_append _ _

-- From time `3 τ` on, every living cell descends from `(0, [false, false])`.
theorem descends_ω₂ {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (t : ℝ)
    (ht : 3 * (Real.log 2 / (b + d)) ≤ t) :
    ∀ e, IsAlive 1 b d ω₂ t e → IsDescendant (0, [false, false]) e := by
  have hτ : 0 < Real.log 2 / (b + d) := div_pos (Real.log_pos one_lt_two) (by linarith)
  rintro ⟨i, p⟩ ⟨⟨hborn, -⟩, hlt⟩
  obtain ⟨rfl, hp⟩ := isBorn_ω₂ hb hd hborn
  rw [birthTime_ω₂, lifetime_ω₂] at hlt
  have hlen : 3 ≤ p.length := by
    by_contra h
    have h1 : (p.length : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp (not_le.mp h)
    nlinarith
  obtain ⟨x, q, rfl⟩ : ∃ x q, p = x :: q := by
    cases p with
    | nil => simp at hlen
    | cons x q => exact ⟨x, q, rfl⟩
  have hq : q = List.replicate q.length false :=
    List.eq_replicate_iff.mpr ⟨rfl, fun y hy ↦ hp y hy⟩
  obtain ⟨m, hm⟩ : ∃ m, q.length = m + 2 := ⟨q.length - 2, by simp at hlen; omega⟩
  have hsuf : x :: q = (x :: List.replicate m false) ++ [false, false] := by
    rw [hq, hm, ← List.replicate_append_replicate]
    rfl
  refine ⟨rfl, ?_⟩
  rw [hsuf]
  exact List.suffix_append _ _

-- The fixation clause of the main theorem applies to `c = (0, [false])` and
-- `c' = (0, [false, false])`: from some time on, every living cell descends from `(0, [false])`.
example : ∀ᶠ t in atTop, ∀ e, IsAlive 1 2 1 ω₂ t e → IsDescendant (0, [false]) e := by
  have h := fixation_kth_surviving_passenger (b := 2) (d := 1) (u := 1) (k := 1) one_pos
    one_lt_two one_pos le_rfl
  obtain ⟨-, -, -, -, -, -, -, -, hfix, -⟩ := h
  refine hfix ω₂ (0, [false]) (0, [false, false]) ?_
    (eventually_atTop.mpr ⟨_, alive_ω₂ two_pos one_pos.le⟩).frequently
    (eventually_atTop.mpr ⟨_, descends_ω₂ two_pos one_pos.le⟩)
  have hτ : (0 : ℝ) < Real.log 2 / (2 + 1) := div_pos (Real.log_pos one_lt_two) (by norm_num)
  rw [birthTime_ω₂, birthTime_ω₂]
  simp only [List.length_cons, List.length_nil]
  push_cast
  linarith

-- That conclusion does not hold at every time: at time `τ` the founder's second daughter
-- `(0, [true])` is alive and does not descend from `(0, [false])`.
example {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d) :
    IsAlive 1 b d ω₂ (Real.log 2 / (b + d)) (0, [true]) ∧
      ¬ IsDescendant (0, [false]) (0, [true]) := by
  have hτ : 0 < Real.log 2 / (b + d) := div_pos (Real.log_pos one_lt_two) (by linarith)
  refine ⟨⟨⟨⟨Nat.zero_lt_one, (divides_ω₂ hb hd _).mpr (by simp)⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [birthTime_ω₂]
    simp
  · rw [birthTime_ω₂, lifetime_ω₂]
    simp only [List.length_singleton, Nat.cast_one, one_mul]
    linarith
  · rintro ⟨-, h⟩
    exact absurd h (by decide)

end DomainsTest.Biology.CancerGenomics.SurvivingPassengerFixation
