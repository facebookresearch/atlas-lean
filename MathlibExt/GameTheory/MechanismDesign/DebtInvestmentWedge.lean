/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Which senior debt levels discourage investment? -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DebtInvestmentWedge
open Finset

/-- **Equity's gross gain from a project behind senior debt.** In scenario $i$, assets
rise from $x_i$ to $x_i+g_i$. A pre-existing senior claim with face $D$ is served first.
Equity receives the positive residual at each asset level, and finances the project cost
in cash outside the firm. Discounted scenario weights are nonnegative. The expression is
the weighted incremental equity receipt before paying the project cost.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, models estate assets
and outstanding claims. The debt seniority and project comparison are defined here. -/
def surplus {I : Type*} [Fintype I] (p x g : I → ℝ) (D : ℝ) :=
  ∑ i, p i * (max 0 (x i + g i - D) - max 0 (x i - D))

/-- **Debt increases remove exactly the project gains they cross.** Assume nonnegative
weights, baseline assets, project increments and debt. Increasing debt from $D$ to $H≥D$
reduces equity's gross project incentive by the weighted lengths of intersections of
$[D,H]$ with $[x_i,x_i+g_i]$. The reduction is zero exactly when every positive-weight
intersection has zero length. At a fixed face the remaining part of gross social gain
accrues to the creditor as increased repayment. The project is socially worthwhile but
equity weakly prefers refusal exactly when its cost lies between equity's gross gain
(inclusive) and the gross social gain (exclusive). The length of this region is the
creditor's incremental receipt. No default tie or point mass contributes spurious length.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, gives the estate
setting. The debt-overhang interval and its exact change with face value are proved here. -/
theorem overhang {I : Type*} [Fintype I] (p x g : I → ℝ) (np : ∀ i, 0 ≤ p i) (nx : ∀ i, 0 ≤ x i)
    (ng : ∀ i, 0 ≤ g i) (D H : ℝ) (senior : 0 ≤ D) (raise : D ≤ H) :
    let W := ∑ i, p i * g i
    let bank := ∑ i, p i * (min D (x i + g i) - min D (x i))
    let width := fun i => max 0 (min H (x i + g i) - max D (x i))
    surplus p x g 0=W ∧ 0 ≤ bank ∧ bank ≤ D * (∑ i, p i) ∧ W - surplus p x g D=bank ∧
      surplus p x g D - surplus p x g H=(∑ i, p i * width i) ∧
      (surplus p x g D=surplus p x g H ↔ ∀ i, 0 < p i → min H (x i + g i) ≤ max D (x i)) ∧
      ∀ c : ℝ, (0 < W - c ∧ surplus p x g D - c ≤ 0) ↔ c ∈ Set.Ico (W - bank) W := by
  intro W bank width
  let E := fun i t => max 0 (x i + g i - t) - max 0 (x i - t)
  have start : surplus p x g 0=W := by
    apply sum_congr rfl; intro i _
    simp [max_eq_right (nx i), max_eq_right (add_nonneg (nx i) (ng i))]
  have cut i (t h : ℝ) (le : t ≤ h) : E i t - E i h=max 0 (min h (x i + g i) - max t (x i)) := by
    dsimp [E]; have n := ng i; simp only [max_def, min_def]; split_ifs <;> linarith
  have split i : g i - E i D=min D (x i + g i) - min D (x i) := by
    have n := ng i; dsimp [E]; simp only [min_def, max_def]; split_ifs <;> linarith
  have sumEq : W - surplus p x g D=bank := by
    dsimp [W, bank, surplus]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _
    rw [← mul_sub,← split]
  have money i : 0 ≤ p i * width i := mul_nonneg (np i) (le_max_left ..)
  have wedge : surplus p x g D - surplus p x g H=∑ i, p i * width i := by
    dsimp [surplus]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _
    rw [← mul_sub]; exact congrArg (p i*·) (cut i D H raise)
  have nn : 0 ≤ bank := sum_nonneg (fun i _ => mul_nonneg (np i) (sub_nonneg.mpr
      (min_le_min_left D (by linarith [ng i]))))
  have cap : bank ≤ D * (∑ i, p i) := by
    rw [mul_sum]; apply sum_le_sum; intro i _
    rw [mul_comm D]; apply mul_le_mul_of_nonneg_left _ (np i)
    linarith [min_le_left D (x i + g i), le_min senior (nx i)]
  refine ⟨start, nn, cap, sumEq, wedge, ?_, ?_⟩
  · constructor
    · intro eq i pos; rw [eq, sub_self] at wedge
      have z := (sum_eq_zero_iff_of_nonneg (fun i _ => money i)).1 wedge.symm i (mem_univ i)
      have v := (mul_eq_zero.mp z).resolve_left pos.ne'; dsimp [width] at v; grind
    · intro ok; have z : (∑ i, p i * width i)=0 := by
        apply sum_eq_zero; intro i _; rcases (np i).eq_or_lt with e|e
        · rw [← e, zero_mul]
        · dsimp [width]; rw [max_eq_left (sub_nonpos.mpr (ok i e)), mul_zero]
      linarith only [z, wedge]
  · intro c; change _ ↔ _ ∧ _; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

end MathlibExt.GameTheory.DebtInvestmentWedge
