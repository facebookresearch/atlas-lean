/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Identifying installments from the final losses of successive creditor cohorts -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.InstallmentSurvival
open Finset

/-- **Unpaid fractions in a proportional installment schedule.** Cohort $i$ arrives before
installment $i$, starting at zero. Every installment leaves the same fraction $r_i$ of all
claims then outstanding. The final unpaid fraction of cohort $i$ is the product of those
factors through the last stage. The empty product at the end is one. At a stage before the
last the statement concerns only claims already present; later arrivals receive no payment.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1 and the following proportional
rule, p. 198, concern a single estate. The staggered installment schedule is defined here. -/
def left (r : ℕ → ℝ) (i n : ℕ) := ∏ k ∈ Ico i n, r k

/-- **Unique proportional installments from positive final unpaid fractions.** Let $C_i$
be the size of cohort $i$ and observe its unpaid fraction $q_i>0$. Append $q_n=1$ to the
observations. The observations can arise from proportional installments exactly when the
fractions are nondecreasing. The unique retention factor at stage $i<n$ is $q_i/q_{i+1}$.
Write $H_i=\sum_{j≤i} C_jq_j$. The payment at that stage is
$H_i(1/q_i-1/q_{i+1})$. Zero payment stages are allowed. Cohort sizes are treated as given
weights; a fraction for a zero-size cohort, if supplied, is a constraint on the schedule
rather than a fraction identifiable from that cohort's cash balance.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1 and the following proportional
rule, p. 198, specify the single-estate setting. The installment inverse is proved here. -/
theorem recover (n : ℕ) (C q : ℕ → ℝ) (qp : ∀ i ≤ n, 0 < q i) (endq : q n = 1) :
    let fits := fun r => ∀ i < n, r i ∈ Set.Icc (0 : ℝ) 1 ∧ left r i n=q i
    let H := fun i => ∑ j ∈ range (i + 1), C j * q j
    ((∃ r, fits r) ↔ ∀ i < n, q i ≤ q (i + 1)) ∧
      ∀ r, fits r → ∀ i < n, r i=q i / q (i + 1) ∧
        (1 - r i) * (∑ j ∈ range (i + 1), C j * left r j i)=H i * (1 / q i - 1 / q (i + 1)) := by
  intro fits H
  have step r i k (lt : i < k) : left r i k=r i * left r (i + 1) k := by
    exact prod_eq_prod_Ico_succ_bot lt r
  have tail {r : ℕ → ℝ} (ok : fits r) i (le : i ≤ n) : left r i n=q i := by
    rcases le.eq_or_lt with rfl|lt
    · simp [left, endq]
    · exact (ok i lt).2
  have identify {r : ℕ → ℝ} (ok : fits r) i (lt : i < n) : r i=q i / q (i + 1) := by
    apply (eq_div_iff (qp _ (by omega)).ne').2
    rw [← tail ok (i + 1) (by omega),← step r i n lt, tail ok i lt.le]
  constructor
  · constructor
    · rintro ⟨r, ok⟩ i lt; have e := (ok i lt).1.2; rw [identify ok i lt] at e
      exact (div_le_one (qp _ (by omega))).1 e
    · intro inc; let r := fun i => q i / q (i + 1)
      have eq (d i : ℕ) (h : i + d=n) : left r i n=q i := by
        induction d generalizing i with
        | zero => simp [show i=n by omega, left, endq]
        | succ d ih =>
          rw [step r i n (by omega), ih (i + 1) (by omega)]
          exact div_mul_cancel₀ _ (qp _ (by omega)).ne'
      exact ⟨r, fun i hi => ⟨⟨div_nonneg (qp _ hi.le).le (qp _ (by omega)).le,
        (div_le_one (qp _ (by omega))).2 (inc i hi)⟩, eq (n - i) i (by omega)⟩⟩
  · intro r ok i hi; refine ⟨identify ok i hi, ?_⟩
    have pre j (le : j ≤ i) : left r j i=q j / q i := by
      apply (eq_div_iff (qp i hi.le).ne').2; rw [← tail ok i hi.le,← tail ok j (le.trans hi.le)]
      exact prod_Ico_consecutive r le hi.le
    have rew : (∑ j ∈ range (i + 1), C j * left r j i)=H i / q i := by
      dsimp [H]; rw [sum_div]; apply sum_congr rfl; intro j hj
      rw [pre j (Nat.lt_succ_iff.mp (mem_range.mp hj))]; ring
    rw [rew, identify ok i hi]; field_simp [(qp i hi.le).ne', (qp (i + 1) (by omega)).ne']

end MathlibExt.GameTheory.InstallmentSurvival
