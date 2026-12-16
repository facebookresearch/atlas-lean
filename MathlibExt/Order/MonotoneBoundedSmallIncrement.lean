/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Small simultaneous increments of bounded monotone sequences

For finitely many monotone sequences `L i` and antitone sequences `U i` with values in `[0, 1]`, for every
`ε > 0` there is an index `k` at which the total increment `∑ i, (|L i (k+1) - L i k| + |U i (k+1) - U i k|)`
is at most `ε` (the increments are summable, with total at most `2 |ι|`).

## Main declarations

* `exists_sum_abs_succ_sub_le_of_monotone_of_antitone`
-/

@[expose] public section

open scoped BigOperators

/-- For finitely many monotone `L i` and antitone `U i` with values in `[0, 1]` and any `ε > 0`, some `k`
has `∑ i, (|L i (k + 1) - L i k| + |U i (k + 1) - U i k|) ≤ ε`. -/
theorem exists_sum_abs_succ_sub_le_of_monotone_of_antitone
    {ι : Type*} [Fintype ι]
    (L U : ι → ℕ → ℝ)
    (hLmono : ∀ i, Monotone (L i))
    (hUanti : ∀ i, Antitone (U i))
    (hLrange : ∀ i k, L i k ∈ Set.Icc (0 : ℝ) 1)
    (hUrange : ∀ i k, U i k ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : ε > 0) :
    ∃ k : ℕ,
      (∑ i, (|L i (k + 1) - L i k| + |U i (k + 1) - U i k|)) ≤ ε := by
  let P : ℕ → ℝ := fun k => ∑ i, (L i k - U i k)
  have hstep (k : ℕ) :
      (∑ i, (|L i (k + 1) - L i k| + |U i (k + 1) - U i k|)) =
        P (k + 1) - P k := by
    dsimp [P]
    calc
      (∑ i, (|L i (k + 1) - L i k| + |U i (k + 1) - U i k|)) =
          ∑ i, ((L i (k + 1) - U i (k + 1)) - (L i k - U i k)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [abs_of_nonneg
              (sub_nonneg.mpr (hLmono i (Nat.le_succ k))),
            abs_of_nonpos
              (sub_nonpos.mpr (hUanti i (Nat.le_succ k)))]
        ring
      _ = (∑ i, (L i (k + 1) - U i (k + 1))) -
          ∑ i, (L i k - U i k) := by
        rw [Finset.sum_sub_distrib]
  by_contra hcontra
  simp only [not_exists, not_le] at hcontra
  have hPstep (k : ℕ) : ε ≤ P (k + 1) - P k := by
    rw [← hstep k]
    exact le_of_lt (hcontra k)
  have hgrowth : ∀ k : ℕ, P 0 + (k : ℝ) * ε ≤ P k := by
    intro k
    induction k with
    | zero =>
        simp
    | succ k ih =>
        calc
          P 0 + (Nat.succ k : ℝ) * ε =
              (P 0 + (k : ℝ) * ε) + ε := by
            rw [Nat.cast_succ]
            ring
          _ ≤ P k + ε := by
            calc
              P 0 + (k : ℝ) * ε + ε =
                  ε + (P 0 + (k : ℝ) * ε) := by
                    ac_rfl
              _ ≤ ε + P k := add_le_add_right ih ε
              _ = P k + ε := by
                    ac_rfl
          _ ≤ P (k + 1) := by
            linarith [hPstep k]
  have hupper (k : ℕ) : P k ≤ (Fintype.card ι : ℝ) := by
    dsimp [P]
    calc
      (∑ i, (L i k - U i k)) ≤ ∑ _i : ι, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hLi := (hLrange i k).2
        have hUi := (hUrange i k).1
        linarith
      _ = (Fintype.card ι : ℝ) := by
        simp
  obtain ⟨k, hk⟩ :=
    exists_nat_gt (((Fintype.card ι : ℝ) - P 0) / ε)
  have hk' :
      (k : ℝ) * ε > (Fintype.card ι : ℝ) - P 0 := by
    exact (div_lt_iff₀ hε).mp hk
  have hk'' :
      P 0 + (k : ℝ) * ε > (Fintype.card ι : ℝ) := by
    linarith
  have hbad : P k > (Fintype.card ι : ℝ) :=
    lt_of_lt_of_le hk'' (hgrowth k)
  exact (not_lt_of_ge (hupper k)) hbad
