/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Selecting a running maximum from noisy reports

At most `k` arriving items may be marked, with no replacements. At every prefix the
best true value marked so far (or zero) must approximate the true running maximum.
Only noisy reports are visible. A threshold depending on the number of marks used
attains the same error as a rule given the entire report stream in advance.
-/

@[expose] public section

namespace MathlibExt.Analysis.Approximation

open Finset

/-- A rule `P` marks at most `k` indices and covers every true value within `R` by
zero or by the true value of a mark no later than that index. This is the running
maximum guarantee at all prefixes. Reports `y` and hidden values `x` are in `[0,M]`
and differ by at most `δ`. Here the rule may use even future reports, but never `x`. -/
def PeakSelection (k : ℕ) (M δ R : ℝ) (P : (ℕ → ℝ) → ℕ → Bool) : Prop :=
  (∀ y n, (∑ i ∈ range n, if P y i then 1 else 0) ≤ k) ∧
  ∀ y x : ℕ → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ M ∧ 0 ≤ x i ∧ x i ≤ M ∧ |x i - y i| ≤ δ) →
    ∀ i, x i ≤ R ∨ ∃ j ≤ i, P y j = true ∧ x i ≤ x j + R

variable {k : ℕ} {M δ R : ℝ}

/-- A necessary bound even with advance access to all reports. One report stream
forces a mark at each of its first `k + 1` positions if the bound fails. The hidden
values witnessing the need for each of these marks may differ. -/
theorem peakSelection_lower_bound (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    {P : (ℕ → ℝ) → ℕ → Bool} (hp : PeakSelection k M δ R P) :
    M ≤ R + k * max 0 (R - 2 * δ) := by
  have hR : 0 ≤ R := by
    rcases hp.2 (fun _ => 0) (fun _ => 0) (fun _ => by simp [hM, hδ]) 0 with h | ⟨_, _, _, h⟩
    · exact h
    · simpa using h
  let d := max 0 (R - 2 * δ)
  have hd : 0 ≤ d := le_max_left _ _
  have hd' : R - 2 * δ ≤ d := le_max_right _ _
  by_contra! small
  change R + k * d < M at small
  let ε := (M - (R + k * d)) / ((k : ℝ) + 1)
  have pos : 0 < (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have he : 0 < ε := div_pos (sub_pos.mpr small) pos
  let u (i : ℕ) := R + ε + (min i k : ℕ) * (d + ε)
  have top : u k = M := by
    simp only [u, min_self]
    have e : ((k : ℝ) + 1) * ε = M - (R + k * d) := mul_div_cancel₀ _ pos.ne'
    linarith only [e]
  have low (i : ℕ) : R < u i := by
    have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) (min i k)) (add_pos_of_nonneg_of_pos hd he).le
    exact lt_add_of_lt_of_nonneg (lt_add_of_pos_right R he) h
  have high (i : ℕ) : u i ≤ M := by
    rw [← top]
    simp only [u, min_self]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right i k))
      (add_pos_of_nonneg_of_pos hd he).le) _
  have sep {j i : ℕ} (hji : j < i) (hi : i ≤ k) : u j + d < u i := by
    have h : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji
    have step := mul_le_mul_of_nonneg_right h (add_pos_of_nonneg_of_pos hd he).le
    simp only [u, min_eq_left (hji.le.trans hi), min_eq_left hi]
    linarith only [step, he]
  -- Send the midpoint of the two possible values at each position.
  let y (j : ℕ) := (u j + max 0 (u j - 2 * δ)) / 2
  have force (i : ℕ) (hi : i ≤ k) : P y i = true := by
    let x (j : ℕ) := if j = i then u j else max 0 (u j - 2 * δ)
    have valid (j : ℕ) : 0 ≤ y j ∧ y j ≤ M ∧ 0 ≤ x j ∧ x j ≤ M ∧ |x j - y j| ≤ δ := by
      have hj := high j
      have hz := hR.trans (low j).le
      have hl : 0 ≤ max 0 (u j - 2 * δ) := le_max_left _ _
      have hu : max 0 (u j - 2 * δ) ≤ u j := max_le hz (by linarith)
      have gap : u j - 2 * δ ≤ max 0 (u j - 2 * δ) := le_max_right _ _
      unfold x y
      rw [abs_le]
      split <;> exact ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith⟩
    rcases hp.2 y x valid i with h | ⟨j, hj, pick, h⟩
    · simp only [x, ite_true] at h
      exact ((low i).not_ge h).elim
    rcases hj.eq_or_lt with rfl | lt
    · exact pick
    simp only [x, ite_true, ite_eq_right lt.ne] at h
    have gap := sep lt hi
    rcases le_total 0 (u j - 2 * δ) with e | e
    · rw [max_eq_right e] at h
      linarith only [h, gap, hd']
    · rw [max_eq_left e] at h
      linarith only [h, low i]
  have many : (∑ i ∈ range (k + 1), if P y i then 1 else 0) = k + 1 := by
    calc
      _ = ∑ _i ∈ range (k + 1), (1 : ℕ) := by
        refine sum_congr rfl fun i hi => ?_
        simp [force i (Nat.le_of_lt_succ (mem_range.mp hi))]
      _ = _ := by simp
  exact (Nat.not_succ_le_self k) (many.symm.trans_le (hp.1 y (k + 1)))

private noncomputable def used (k : ℕ) (δ R d : ℝ) (y : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let c := used k δ R d y n
    if c < k ∧ R + c * d < y n + δ then c + 1 else c

/-- Exact feasibility with irrevocable decisions based only on reports through the
current time. After each mark the selection threshold rises by `max 0 (R - 2δ)`.
Equality in the bound is sufficient, including for zero marks. -/
theorem peakSelection_iff (hM : 0 ≤ M) (hδ : 0 ≤ δ) :
    (∃ P, PeakSelection k M δ R P ∧
      ∀ y z i, (∀ j ≤ i, y j = z j) → P y i = P z i) ↔
    M ≤ R + k * max 0 (R - 2 * δ) := by
  constructor
  · rintro ⟨P, hp, _⟩
    exact peakSelection_lower_bound hM hδ hp
  intro bound
  by_cases hm : M ≤ R
  · refine ⟨fun _ _ => false, ⟨by simp, ?_⟩, fun _ _ _ _ => rfl⟩
    exact fun _ _ h i => Or.inl ((h i).2.2.2.1.trans hm)
  have hd : 0 < R - 2 * δ := by
    by_contra! h
    rw [max_eq_left h, mul_zero, add_zero] at bound
    exact hm bound
  rw [max_eq_right hd.le] at bound
  let d := R - 2 * δ
  let C := used k δ R d
  let P (y : ℕ → ℝ) (n : ℕ) := decide (C y n < k ∧ R + C y n * d < y n + δ)
  have update (y : ℕ → ℝ) (n : ℕ) : C y (n + 1) =
      if C y n < k ∧ R + C y n * d < y n + δ then C y n + 1 else C y n := by
    rw [show C = used k δ R d from rfl, used]
  have count (y : ℕ → ℝ) (n : ℕ) :
      (∑ i ∈ range n, if P y i then 1 else 0) = C y n ∧ C y n ≤ k := by
    induction n with
    | zero => simp [C, used]
    | succ n ih =>
      rw [sum_range_succ, ih.1, update]
      by_cases h : C y n < k ∧ R + C y n * d < y n + δ
      · have room : C y n + 1 ≤ k := h.1
        simp [P, h, room]
      · simp [P, h, ih.2]
  refine ⟨P, ⟨fun y n => (count y n).1.trans_le (count y n).2, ?_⟩, ?_⟩
  · intro y x valid i
    have witness (n : ℕ) : C y n = 0 ∨ ∃ j < n, P y j = true ∧ C y n * d ≤ x j := by
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [update]
        split
        · next h =>
            refine Or.inr ⟨n, Nat.lt_succ_self _, by simp [P, h], ?_⟩
            have err := (abs_le.mp (valid n).2.2.2.2).1
            rw [Nat.cast_add_one]
            unfold d at *
            linarith only [h.2, err]
        · rcases ih with e | ⟨j, hj, hit, h⟩
          · exact Or.inl e
          · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hit, h⟩
    by_cases pick : C y i < k ∧ R + C y i * d < y i + δ
    · exact Or.inr ⟨i, le_rfl, by simp [P, pick], le_add_of_nonneg_right (by linarith)⟩
    have cover : x i ≤ R + C y i * d := by
      rcases (count y i).2.eq_or_lt with e | lt
      · rw [e]
        exact (valid i).2.2.2.1.trans bound
      · have h := le_of_not_gt (fun gt => pick ⟨lt, gt⟩)
        linarith only [h, (abs_le.mp (valid i).2.2.2.2).2]
    rcases witness i with zero | ⟨j, hj, hit, h⟩
    · left
      simpa [zero] using cover
    · exact Or.inr ⟨j, hj.le, hit, by linarith only [h, cover]⟩
  · intro y z i agree
    have history (n : ℕ) (hn : n ≤ i) : C y n = C z n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [update, update z, ih (by omega), agree n (by omega)]
    simp only [P, history i le_rfl, agree i le_rfl]

/-- The optimal worst-case additive loss is the smaller of the entire range and
`(M + 2 k δ) / (k + 1)`. This is an attained minimum over online rules. -/
theorem isLeast_peakSelection (k : ℕ) (hM : 0 ≤ M) (hδ : 0 ≤ δ) :
    IsLeast {R | ∃ P, PeakSelection k M δ R P ∧
      ∀ y z i, (∀ j ≤ i, y j = z j) → P y i = P z i}
      (min M ((M + 2 * k * δ) / ((k : ℝ) + 1))) := by
  have formula (r : ℝ) : M ≤ r + k * max 0 (r - 2 * δ) ↔
      min M ((M + 2 * k * δ) / ((k : ℝ) + 1)) ≤ r := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    rw [min_le_iff, div_le_iff₀ (by linarith : (0 : ℝ) < k + 1)]
    rcases le_total 0 (r - 2 * δ) with h | h
    · rw [max_eq_right h]
      have hn := mul_nonneg hk h
      constructor
      · exact fun e => Or.inr (by linarith)
      · rintro (e | e) <;> linarith
    · rw [max_eq_left h, mul_zero, add_zero]
      have hn := mul_nonpos_of_nonneg_of_nonpos hk h
      exact ⟨Or.inl, fun e => e.elim id (fun _ => by linarith)⟩
  exact ⟨(peakSelection_iff hM hδ).2 ((formula _).2 le_rfl),
    fun _ h => (formula _).1 ((peakSelection_iff hM hδ).1 h)⟩

end MathlibExt.Analysis.Approximation
