/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.LinearCombination

/-!
# Learning-rate weights of optimistic Q-learning

Optimistic Q-learning (C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, *Is Q-learning Provably
Efficient?*, NeurIPS 2018) moves an entry of its table toward a new target at the entry's `t`-th
update with the learning rate `α_t = (H + 1) / (H + t)`, their (3.1). Their (4.2) introduces the
weights `α_t^0 = ∏_{j=1}^t (1 - α_j)` and `α_t^i = α_i ∏_{j=i+1}^t (1 - α_j)` for `1 ≤ i ≤ t`.

## Main definitions

* `learningRate H t`: the learning rate `α_t = (H + 1) / (H + t)`.
* `learningRateWeight H t i`: the weight `α_t^i`, which is `α_t^0` at `i = 0`.

## Main results

* `learningRateWeight_properties`: for `H ≥ 1`, the weights `α_t^1, …, α_t^t` sum to one for
  `t ≥ 1`, `∑_i α_t^i / √i` lies between `1 / √t` and `2 / √t`, the largest weight and the sum of
  the squared weights are at most `2H / t`, and `∑_{t ≥ i} α_t^i = 1 + 1/H` (the facts after (4.2)
  and Lemma 4.1 of the source).

## Implementation notes

`H` is real. The source's `H` is the number of steps of an episode, a positive integer; every
result here needs only `H ≥ 1`. The series `∑_{t ≥ i} α_t^i` is written as `∑_{k ≥ 0} α_{i+k}^i`.
-/

@[expose] public section

open Finset Filter Topology

namespace Cslib.MachineLearning.OptimisticQLearning

/- The learning rate `α_t = (H + 1) / (H + t)` of the `t`-th update of an entry. -/
noncomputable def learningRate (H : ℝ) (t : ℕ) : ℝ := (H + 1) / (H + t)

/-- **Weights defined by the learning rate of optimistic Q-learning.**
For a real `H` and natural numbers `t` and `i`, with `α_j = (H + 1) / (H + j)`,
`learningRateWeight H t i` is `α_t^0 = ∏_{j=1}^t (1 - α_j)` when `i = 0`, and
`α_t^i = α_i ∏_{j=i+1}^t (1 - α_j)` when `i ≥ 1`. An empty product is `1`, so `α_0^0 = 1`, and the
value is `α_i` when `1 ≤ i` and `t ≤ i`; `α_j = 0` when `H + j = 0`, as `x / 0 = 0`.

Source: C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, "Is Q-learning Provably Efficient?",
Advances in Neural Information Processing Systems 31 (NeurIPS 2018), the learning rate (3.1) and
the weights (4.2), where `H` is the number of steps of an episode. -/
noncomputable def learningRateWeight (H : ℝ) (t i : ℕ) : ℝ :=
  (if i = 0 then 1 else learningRate H i) * ∏ j ∈ Ioc i t, (1 - learningRate H j)

section Lemmas

variable {H : ℝ}

private lemma learningRate_one (hH : 1 ≤ H) : learningRate H 1 = 1 := by
  unfold learningRate
  rw [Nat.cast_one]
  exact div_self (by linarith)

private lemma learningRate_nonneg (hH : 1 ≤ H) (j : ℕ) : 0 ≤ learningRate H j := by
  have : (0 : ℝ) ≤ j := j.cast_nonneg
  unfold learningRate
  apply div_nonneg <;> linarith

private lemma one_sub_learningRate (hH : 1 ≤ H) (j : ℕ) :
    1 - learningRate H j = ((j : ℝ) - 1) / (H + j) := by
  have : (0 : ℝ) ≤ j := j.cast_nonneg
  have hpos : (0 : ℝ) < H + j := by linarith
  unfold learningRate
  field_simp
  ring

private lemma one_sub_learningRate_nonneg (hH : 1 ≤ H) {j : ℕ} (hj : 1 ≤ j) :
    0 ≤ 1 - learningRate H j := by
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj
  rw [one_sub_learningRate hH]
  apply div_nonneg <;> linarith

/- The update at `t + 1` multiplies each old weight (`i ≤ t`) by `1 - α_{t+1}`; the new target has
weight `α_{t+1}`. -/
private lemma learningRateWeight_succ (H : ℝ) {t i : ℕ} (h : i ≤ t) :
    learningRateWeight H (t + 1) i = (1 - learningRate H (t + 1)) * learningRateWeight H t i := by
  unfold learningRateWeight
  rw [prod_Ioc_succ_top h]
  ring

private lemma learningRateWeight_self (H : ℝ) {i : ℕ} (hi : i ≠ 0) :
    learningRateWeight H i i = learningRate H i := by
  simp [learningRateWeight, hi]

private lemma learningRateWeight_nonneg (hH : 1 ≤ H) (t i : ℕ) :
    0 ≤ learningRateWeight H t i := by
  unfold learningRateWeight
  apply mul_nonneg
  · split_ifs
    · exact zero_le_one
    · exact learningRate_nonneg hH i
  · refine prod_nonneg fun j hj ↦ one_sub_learningRate_nonneg hH ?_
    have := (mem_Ioc.1 hj).1
    omega

/-! ### The weights sum to one -/

/- `α_t^0 + ∑_{i=1}^t α_t^i = 1` for every `t` and every `H`. -/
private lemma learningRateWeight_zero_add_sum (H : ℝ) (t : ℕ) :
    learningRateWeight H t 0 + ∑ i ∈ Icc 1 t, learningRateWeight H t i = 1 := by
  induction t with
  | zero => simp [learningRateWeight]
  | succ t ih =>
    have hsum : ∑ i ∈ Icc 1 t, learningRateWeight H (t + 1) i =
        (1 - learningRate H (t + 1)) * ∑ i ∈ Icc 1 t, learningRateWeight H t i := by
      rw [mul_sum]
      exact sum_congr rfl fun i hi ↦ learningRateWeight_succ H (mem_Icc.1 hi).2
    rw [sum_Icc_succ_top (by omega), hsum, learningRateWeight_succ H (Nat.zero_le t),
      learningRateWeight_self H (Nat.succ_ne_zero t)]
    linear_combination (1 - learningRate H (t + 1)) * ih

private lemma learningRateWeight_zero_of_one_le (hH : 1 ≤ H) {t : ℕ} (ht : 1 ≤ t) :
    learningRateWeight H t 0 = 0 := by
  simp only [learningRateWeight, ↓reduceIte, one_mul]
  exact prod_eq_zero (i := 1) (mem_Ioc.2 ⟨zero_lt_one, ht⟩) (by rw [learningRate_one hH, sub_self])

private lemma sum_learningRateWeight (hH : 1 ≤ H) {t : ℕ} (ht : 1 ≤ t) :
    ∑ i ∈ Icc 1 t, learningRateWeight H t i = 1 := by
  have := learningRateWeight_zero_add_sum H t
  rwa [learningRateWeight_zero_of_one_le hH ht, zero_add] at this

/-! ### The weighted sum of `1 / √i` -/

private lemma sum_div_sqrt_succ (H : ℝ) (t : ℕ) :
    ∑ i ∈ Icc 1 (t + 1), learningRateWeight H (t + 1) i / √(i : ℝ) =
      (1 - learningRate H (t + 1)) * ∑ i ∈ Icc 1 t, learningRateWeight H t i / √(i : ℝ) +
        learningRate H (t + 1) / √((t + 1 : ℕ) : ℝ) := by
  rw [sum_Icc_succ_top (by omega), learningRateWeight_self H (Nat.succ_ne_zero t), mul_sum]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  rw [learningRateWeight_succ H (mem_Icc.1 hi).2, mul_div_assoc]

/- The step of the induction on `t` for the upper bound: with `x = √t` and `y = √(t + 1)`,
`t / (H + t + 1) * (2 / x) + (H + 1) / (H + t + 1) / y ≤ 2 / y`. -/
private lemma upper_step (hH : 1 ≤ H) {t : ℝ} (ht : 1 ≤ t) :
    t / (H + t + 1) * (2 / √t) + (H + 1) / (H + t + 1) / √(t + 1) ≤ 2 / √(t + 1) := by
  set x := √t
  set y := √(t + 1)
  have hx : 0 < x := Real.sqrt_pos.2 (by linarith)
  have hy : 0 < y := Real.sqrt_pos.2 (by linarith)
  have hxy : x ≤ y := Real.sqrt_le_sqrt (by linarith)
  have hx2 : x * x = t := Real.mul_self_sqrt (by linarith)
  have hy2 : y * y = t + 1 := Real.mul_self_sqrt (by linarith)
  have hD : 0 < H + t + 1 := by linarith
  have hlhs : t / (H + t + 1) * (2 / x) + (H + 1) / (H + t + 1) / y =
      (2 * t * y + (H + 1) * x) / ((H + t + 1) * x * y) := by
    field_simp
  have hrhs : 2 / y = 2 * (H + t + 1) * x / ((H + t + 1) * x * y) := by
    field_simp
  rw [hlhs, hrhs]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have key : 2 * (H + t + 1) * x - (2 * t * y + (H + 1) * x) =
      x * (H - 1) + 2 * (x * y * (y - x)) := by
    linear_combination (2 * x) * hy2.symm - (2 * y) * hx2.symm
  have h₁ : 0 ≤ x * (H - 1) := mul_nonneg hx.le (by linarith)
  have h₂ : 0 ≤ x * y * (y - x) := mul_nonneg (mul_nonneg hx.le hy.le) (by linarith)
  linarith

private lemma sum_div_sqrt_bounds (hH : 1 ≤ H) {t : ℕ} (ht : 1 ≤ t) :
    1 / √(t : ℝ) ≤ ∑ i ∈ Icc 1 t, learningRateWeight H t i / √(i : ℝ) ∧
      ∑ i ∈ Icc 1 t, learningRateWeight H t i / √(i : ℝ) ≤ 2 / √(t : ℝ) := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [Icc_self, sum_singleton, learningRateWeight_self H one_ne_zero, learningRate_one hH]
    norm_num
  | succ t ht ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    rw [sum_div_sqrt_succ]
    set S := ∑ i ∈ Icc 1 t, learningRateWeight H t i / √(i : ℝ)
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hcast : ((t + 1 : ℕ) : ℝ) = t + 1 := by push_cast; ring
    have ha : learningRate H (t + 1) = (H + 1) / (H + t + 1) := by
      unfold learningRate
      rw [hcast, add_assoc]
    have hb : 1 - learningRate H (t + 1) = t / (H + t + 1) := by
      rw [one_sub_learningRate hH, hcast, add_sub_cancel_right, add_assoc]
    have hb0 : 0 ≤ 1 - learningRate H (t + 1) := one_sub_learningRate_nonneg hH (by omega)
    have hx : 0 < √(t : ℝ) := Real.sqrt_pos.2 (by linarith)
    have hxy : √(t : ℝ) ≤ √((t + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by rw [hcast]; linarith)
    constructor
    · calc 1 / √((t + 1 : ℕ) : ℝ)
          = (1 - learningRate H (t + 1)) * (1 / √((t + 1 : ℕ) : ℝ)) +
              learningRate H (t + 1) / √((t + 1 : ℕ) : ℝ) := by ring
        _ ≤ (1 - learningRate H (t + 1)) * (1 / √(t : ℝ)) +
              learningRate H (t + 1) / √((t + 1 : ℕ) : ℝ) := by
            gcongr
        _ ≤ (1 - learningRate H (t + 1)) * S + learningRate H (t + 1) / √((t + 1 : ℕ) : ℝ) := by
            gcongr
    · calc (1 - learningRate H (t + 1)) * S + learningRate H (t + 1) / √((t + 1 : ℕ) : ℝ)
          ≤ (1 - learningRate H (t + 1)) * (2 / √(t : ℝ)) +
              learningRate H (t + 1) / √((t + 1 : ℕ) : ℝ) := by
            gcongr
        _ ≤ 2 / √((t + 1 : ℕ) : ℝ) := by
            rw [hb, ha, hcast]
            exact upper_step hH ht'

/-! ### The largest weight and the sum of the squared weights -/

private lemma learningRateWeight_le (hH : 1 ≤ H) {i t : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) :
    learningRateWeight H t i ≤ (H + 1) / (H + t) := by
  induction t, hit using Nat.le_induction with
  | base => rw [learningRateWeight_self H (by omega)]; exact le_rfl
  | succ t hit ih =>
    have ht : (0 : ℝ) ≤ t := t.cast_nonneg
    have hcast : ((t + 1 : ℕ) : ℝ) = t + 1 := by push_cast; ring
    have hb : 1 - learningRate H (t + 1) = t / (H + t + 1) := by
      rw [one_sub_learningRate hH, hcast, add_sub_cancel_right, add_assoc]
    rw [learningRateWeight_succ H hit, hb, hcast]
    calc t / (H + t + 1) * learningRateWeight H t i ≤ t / (H + t + 1) * ((H + 1) / (H + t)) := by
          gcongr
      _ ≤ (H + 1) / (H + (t + 1)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by linarith)]
          have : 0 ≤ (H + 1) * (H + t + 1) * H := by positivity
          nlinarith

private lemma rate_le (hH : 1 ≤ H) {t : ℕ} (ht : 1 ≤ t) : (H + 1) / (H + t) ≤ 2 * H / t := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have : 0 ≤ (t : ℝ) * (H - 1) := mul_nonneg (by linarith) (by linarith)
  nlinarith

private lemma learningRateWeight_le_two_mul_div (hH : 1 ≤ H) {i t : ℕ} (hi : 1 ≤ i)
    (hit : i ≤ t) : learningRateWeight H t i ≤ 2 * H / t :=
  (learningRateWeight_le hH hi hit).trans (rate_le hH (hi.trans hit))

private lemma sum_sq_learningRateWeight_le (hH : 1 ≤ H) {t : ℕ} (ht : 1 ≤ t) :
    ∑ i ∈ Icc 1 t, learningRateWeight H t i ^ 2 ≤ 2 * H / t := by
  calc ∑ i ∈ Icc 1 t, learningRateWeight H t i ^ 2
      ≤ ∑ i ∈ Icc 1 t, learningRateWeight H t i * (2 * H / t) := by
        refine sum_le_sum fun i hi ↦ ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (learningRateWeight_le_two_mul_div hH (mem_Icc.1 hi).1 (mem_Icc.1 hi).2)
          (learningRateWeight_nonneg hH t i)
    _ = 2 * H / t := by rw [← sum_mul, sum_learningRateWeight hH ht, one_mul]

/-! ### The total weight of a fixed target -/

private lemma hasSum_learningRateWeight (hH : 1 ≤ H) {i : ℕ} (hi : 1 ≤ i) :
    HasSum (fun k : ℕ ↦ learningRateWeight H (i + k) i) (1 + 1 / H) := by
  have hH0 : 0 < H := by linarith
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  -- `u n = α_{i+n}^i (H + i + n)`, so that `α_{i+n}^i = (u n - u (n + 1)) / H`.
  set u : ℕ → ℝ := fun n ↦ learningRateWeight H (i + n) i * (H + (i + n : ℕ)) with hu
  have hu_succ : ∀ n, u (n + 1) = (i + n : ℕ) * learningRateWeight H (i + n) i := by
    intro n
    simp only [hu]
    rw [← add_assoc, learningRateWeight_succ H (Nat.le_add_right i n), one_sub_learningRate hH]
    have : (0 : ℝ) < H + ((i + n + 1 : ℕ) : ℝ) := by positivity
    field_simp
    push_cast
    ring
  have htel : ∀ n, learningRateWeight H (i + n) i = u n / H - u (n + 1) / H := by
    intro n
    rw [hu_succ]
    simp only [hu]
    field_simp
    ring
  have hu0 : u 0 = H + 1 := by
    simp only [hu, add_zero]
    rw [learningRateWeight_self H (by omega)]
    unfold learningRate
    have : (0 : ℝ) < H + i := by linarith
    field_simp
  -- `u n ≤ (H + 1) i / (i + n)`.
  have hbound : ∀ n, u n ≤ (H + 1) * i / ((i + n : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero =>
      rw [hu0, add_zero, mul_div_assoc, div_self (by linarith), mul_one]
    | succ n ih =>
      have hin : (1 : ℝ) ≤ ((i + n : ℕ) : ℝ) := by exact_mod_cast (hi.trans (Nat.le_add_right i n))
      have hu_eq : u (n + 1) = (i + n : ℕ) / (H + (i + n : ℕ)) * u n := by
        rw [hu_succ]
        simp only [hu]
        have : (0 : ℝ) < H + ((i + n : ℕ) : ℝ) := by linarith
        field_simp
      have hcast : ((i + (n + 1) : ℕ) : ℝ) = ((i + n : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hu_eq, hcast]
      calc ((i + n : ℕ) : ℝ) / (H + (i + n : ℕ)) * u n
          ≤ ((i + n : ℕ) : ℝ) / (H + (i + n : ℕ)) * ((H + 1) * i / (i + n : ℕ)) := by
            gcongr
        _ = (H + 1) * i / (H + (i + n : ℕ)) := by
            field_simp
        _ ≤ (H + 1) * i / ((i + n : ℕ) + 1) := by
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hu_nonneg : ∀ n, 0 ≤ u n := fun n ↦
    mul_nonneg (learningRateWeight_nonneg hH _ _) (by positivity)
  -- So `u n / H → 0`.
  have hlim : Tendsto (fun n ↦ u n / H) atTop (𝓝 0) := by
    have hC : Tendsto (fun n : ℕ ↦ (H + 1) * i / H * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((H + 1) * i / H)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC
      (fun n ↦ div_nonneg (hu_nonneg n) hH0.le) fun n ↦ ?_
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hle : (H + 1) * i / ((i + n : ℕ) : ℝ) ≤ (H + 1) * i / ((n : ℝ) + 1) := by
      push_cast
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    calc u n / H ≤ (H + 1) * i / ((n : ℝ) + 1) / H := by
          gcongr
          exact (hbound n).trans hle
      _ = (H + 1) * i / H * (1 / ((n : ℝ) + 1)) := by
          field_simp
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ learningRateWeight_nonneg hH _ _)]
  have hpartial : ∀ n, ∑ k ∈ range n, learningRateWeight H (i + k) i = u 0 / H - u n / H := by
    intro n
    rw [sum_congr rfl fun k _ ↦ htel k, sum_range_sub' (fun k ↦ u k / H)]
  simp_rw [hpartial]
  have h1 : u 0 / H = 1 + 1 / H := by
    rw [hu0]
    field_simp
  rw [h1]
  simpa using (tendsto_const_nhds (x := 1 + 1 / H)).sub hlim

end Lemmas

/-- **Learning-rate weights of optimistic Q-learning.**
Let `H ≥ 1` be real, let `α_t = (H + 1) / (H + t)` for `t ≥ 1`, and let `α_t^i` be
`learningRateWeight H t i`: `α_t^0 = ∏_{j=1}^t (1 - α_j)` and `α_t^i = α_i ∏_{j=i+1}^t (1 - α_j)`
for `1 ≤ i ≤ t`. Then `α_t^0 = 0` and `∑_{i=1}^t α_t^i = 1` for every `t ≥ 1`, while `α_0^0 = 1`
and the sum `∑_{i=1}^0 α_0^i` is empty, equal to `0`; and

1. `1 / √t ≤ ∑_{i=1}^t α_t^i / √i ≤ 2 / √t` for every `t ≥ 1`;
2. `max_{1 ≤ i ≤ t} α_t^i ≤ 2H / t` and `∑_{i=1}^t (α_t^i)^2 ≤ 2H / t` for every `t ≥ 1`;
3. `∑_{t=i}^∞ α_t^i = 1 + 1/H` for every `i ≥ 1`: the series `∑_{k ≥ 0} α_{i+k}^i` converges,
   with sum `1 + 1/H` (`HasSum`).

Source: C. Jin, Z. Allen-Zhu, S. Bubeck and M. I. Jordan, "Is Q-learning Provably Efficient?",
Advances in Neural Information Processing Systems 31 (NeurIPS 2018), the facts stated after (4.2)
and Lemma 4.1, proved in Appendix B of the full version, arXiv:1807.03765v1, for `H` the number
of steps of an episode. -/
theorem learningRateWeight_properties {H : ℝ} (hH : 1 ≤ H) :
    (∀ t : ℕ, 1 ≤ t →
      learningRateWeight H t 0 = 0 ∧ ∑ i ∈ Icc 1 t, learningRateWeight H t i = 1) ∧
    (learningRateWeight H 0 0 = 1 ∧ ∑ i ∈ Icc 1 0, learningRateWeight H 0 i = 0) ∧
    (∀ t : ℕ, 1 ≤ t →
      1 / √(t : ℝ) ≤ ∑ i ∈ Icc 1 t, learningRateWeight H t i / √(i : ℝ) ∧
        ∑ i ∈ Icc 1 t, learningRateWeight H t i / √(i : ℝ) ≤ 2 / √(t : ℝ)) ∧
    (∀ (t : ℕ) (ht : 1 ≤ t),
      (Icc 1 t).sup' (nonempty_Icc.2 ht) (learningRateWeight H t) ≤ 2 * H / t ∧
        ∑ i ∈ Icc 1 t, learningRateWeight H t i ^ 2 ≤ 2 * H / t) ∧
    (∀ i : ℕ, 1 ≤ i → HasSum (fun k : ℕ ↦ learningRateWeight H (i + k) i) (1 + 1 / H)) :=
  ⟨fun _ ht ↦ ⟨learningRateWeight_zero_of_one_le hH ht, sum_learningRateWeight hH ht⟩,
    ⟨by simp [learningRateWeight], by simp⟩,
    fun _ ht ↦ sum_div_sqrt_bounds hH ht,
    fun _ ht ↦ ⟨sup'_le _ _ fun _ hi ↦
      learningRateWeight_le_two_mul_div hH (mem_Icc.1 hi).1 (mem_Icc.1 hi).2,
      sum_sq_learningRateWeight_le hH ht⟩,
    fun _ hi ↦ hasSum_learningRateWeight hH hi⟩

end Cslib.MachineLearning.OptimisticQLearning
