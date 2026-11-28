/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Binomial

/-!
# Maximum likelihood for a bounded binomial size

Fix a success probability `0 < q < 1` and observation `z`; it is the number of trials, not `q`,
that varies. On the integer interval from `z` to `y`, the larger maximizer of the binomial
mass at `z` is `min y ⌊z / q⌋₊`. A second maximizer occurs exactly when the likelihood ratio
is one at a feasible step. All likelihoods below are singleton masses of Mathlib's `binomial`.
-/

public section

namespace ProbabilityTheory

private theorem binomial_mass_pos {q : unitInterval} {z n : ℕ}
    (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) < 1) (hzn : z ≤ n) :
    0 < (binomial n q).real {z} := by
  rw [binomial_real_singleton]
  exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hzn)) (pow_pos hq _))
    (pow_pos (sub_pos.mpr hq') _)

/-- Ratio of neighboring likelihoods when the number of successes is fixed and the number of
trials increases from `n` to `n + 1`. The denominator mass is positive for `z ≤ n`. -/
theorem binomial_size_likelihoodRatio {q : unitInterval} {z n : ℕ}
    (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) < 1) (hzn : z ≤ n) :
    (binomial (n + 1) q).real {z} / (binomial n q).real {z} =
      (n + 1) * (1 - (q : ℝ)) / (n + 1 - z) := by
  have hnz : (z : ℝ) ≤ n := by exact_mod_cast hzn
  apply (div_eq_div_iff (binomial_mass_pos hq hq' hzn).ne' (by linarith)).2
  have hc := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq n z)
  simp only [Nat.cast_mul, Nat.cast_sub (show z ≤ n + 1 by omega), Nat.cast_add,
    Nat.cast_one] at hc
  rw [binomial_real_singleton, binomial_real_singleton,
    show n + 1 - z = n - z + 1 by omega, pow_succ]
  linear_combination -((q : ℝ) ^ z * (1 - (q : ℝ)) ^ (n - z) * (1 - (q : ℝ))) * hc

private theorem binomial_step {q : unitInterval} {z n : ℕ}
    (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) < 1) (hzn : z ≤ n) :
    ((binomial n q).real {z} ≤ (binomial (n + 1) q).real {z} ↔ (n : ℝ) + 1 ≤ z / q) ∧
    ((binomial (n + 1) q).real {z} ≤ (binomial n q).real {z} ↔ z / (q : ℝ) ≤ n + 1) := by
  have hpos := binomial_mass_pos hq hq' hzn
  have hnz : (z : ℝ) ≤ n := by exact_mod_cast hzn
  have hd : 0 < (n : ℝ) + 1 - z := by linarith
  rw [← one_le_div hpos, ← div_le_one hpos, binomial_size_likelihoodRatio hq hq' hzn,
    one_le_div hd, div_le_one hd, le_div_iff₀ hq, div_le_iff₀ hq]
  constructor <;> constructor <;> intro h <;> linarith

private theorem binomial_mass_le_on_left {q : unitInterval} {z : ℕ}
    (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) < 1)
    {a b : ℕ} (ha : z ≤ a) (hab : a ≤ b) (hb : (b : ℝ) ≤ z / q) :
    (binomial a q).real {z} ≤ (binomial b q).real {z} := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n han ih =>
    have hn : (n : ℝ) + 1 ≤ z / q := by exact_mod_cast hb
    exact (ih (by linarith)).trans ((binomial_step hq hq' (ha.trans han)).1.mpr hn)

private theorem binomial_mass_le_on_right {q : unitInterval} {z : ℕ}
    (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) < 1)
    {a b : ℕ} (ha : z ≤ a) (hab : a ≤ b) (hc : z / (q : ℝ) ≤ a + 1) :
    (binomial b q).real {z} ≤ (binomial a q).real {z} := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n han ih =>
    have hn : (a : ℝ) ≤ n := by exact_mod_cast han
    exact ((binomial_step hq hq' (ha.trans han)).2.mpr (by linarith)).trans ih

/-- On the feasible interval, a size is a global maximizer exactly when it is no higher than
`z/q` and either it is the cap or its successor is at least `z/q`. Non-strict comparisons
retain ties at an integral crossing, including a crossing exactly at the cap. -/
theorem isMaxOn_binomial_size_iff {q : unitInterval} {z w y : ℕ}
    (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) < 1)
    (hzw : z ≤ w) (hwy : w ≤ y) :
    IsMaxOn (fun n => (binomial n q).real {z}) (Set.Icc z y) w ↔
      (w : ℝ) ≤ z / q ∧ (w = y ∨ z / (q : ℝ) ≤ w + 1) := by
  rw [isMaxOn_iff]
  constructor
  · intro h
    constructor
    · rcases hzw.eq_or_lt with rfl | hlt
      · exact le_div_self (Nat.cast_nonneg _) hq hq'.le
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
        exact_mod_cast (binomial_step hq hq' (by omega : z ≤ n)).1.mp (h n ⟨by omega, by omega⟩)
    · by_cases hcap : w = y
      · exact Or.inl hcap
      · exact Or.inr ((binomial_step hq hq' hzw).2.mp (h (w + 1) ⟨by omega, by omega⟩))
  · rintro ⟨hleft, hright⟩ n ⟨hzn, hny⟩
    rcases le_or_gt n w with h | h
    · exact binomial_mass_le_on_left hq hq' hzn h hleft
    · exact binomial_mass_le_on_right hq hq' hzw h.le (hright.resolve_left (by omega))

/-- **All constrained binomial size MLEs.** Among `z ≤ w ≤ y`, take the smaller of the cap and
`⌊z/q⌋`. The only other possibility is the predecessor of an integral `z/q` within the cap.
In particular the latter alternative is impossible for `z = 0` or a crossing above `y`. -/
theorem isMaxOn_binomial_size_iff_floor {q : unitInterval} {z w y : ℕ}
    (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) < 1)
    (hzw : z ≤ w) (hwy : w ≤ y) :
    IsMaxOn (fun n => (binomial n q).real {z}) (Set.Icc z y) w ↔
      w = min y ⌊z / (q : ℝ)⌋₊ ∨ (w < y ∧ (w : ℝ) + 1 = z / q) := by
  rw [isMaxOn_binomial_size_iff hq hq' hzw hwy]
  set t : ℝ := z / (q : ℝ)
  have ht : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hq.le
  have hf := Nat.floor_le ht
  constructor
  · rintro ⟨hw, hc⟩
    have hwf := Nat.le_floor hw
    by_cases h : w = min y ⌊t⌋₊
    · exact Or.inl h
    · have hlt : w + 1 ≤ ⌊t⌋₊ := by omega
      have hn : (w : ℝ) + 1 ≤ ⌊t⌋₊ := by exact_mod_cast hlt
      exact Or.inr ⟨by omega, le_antisymm (hn.trans hf) (hc.resolve_left (by omega))⟩
  · rintro (rfl | ⟨_, he⟩)
    · rw [Nat.cast_min]
      refine ⟨(min_le_right _ _).trans hf, ?_⟩
      rcases le_total y ⌊t⌋₊ with hy | hy
      · exact Or.inl (min_eq_left hy)
      · right
        rw [min_eq_right (Nat.cast_le.mpr hy)]
        exact (Nat.lt_floor_add_one t).le
    · exact ⟨by linarith, Or.inr he.ge⟩

/-- The upper choice of maximizer is always feasible and maximizes the actual likelihood,
including when there are no successes or the unconstrained optimum is above the cap. -/
theorem binomial_size_mle {q : unitInterval} {z y : ℕ}
    (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) < 1) (hzy : z ≤ y) :
    min y ⌊z / (q : ℝ)⌋₊ ∈ Set.Icc z y ∧
      IsMaxOn (fun n => (binomial n q).real {z}) (Set.Icc z y) (min y ⌊z / (q : ℝ)⌋₊) := by
  have hlow := le_min hzy (Nat.le_floor (le_div_self (Nat.cast_nonneg z) hq hq'.le))
  exact ⟨⟨hlow, min_le_left _ _⟩,
    (isMaxOn_binomial_size_iff_floor hq hq' hlow (min_le_left _ _)).2 (Or.inl rfl)⟩

end ProbabilityTheory
