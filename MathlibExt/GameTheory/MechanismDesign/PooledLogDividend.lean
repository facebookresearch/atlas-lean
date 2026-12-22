/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Guaranteed dividend from a common logarithmic forecast -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PooledLogDividend
open Finset Real

/-- **Realized coalition gain from reporting in common.** A finite coalition with nonnegative
weights summing to one reports positive probability vectors on the same finite outcome set.
If everyone replaces their forecast by $r$, the realized gain at outcome $j$ is the common
log score minus the coalition's original weighted score there. All logarithms are natural.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, gives the logarithmic
scoring rule. The coalition's common-report dividend is defined here. -/
def gain {I J : Type*} [Fintype I] (w : I → ℝ) (p : I → J → ℝ) (r : J → ℝ) (j : J) :=
  log (r j) - (∑ i, w i * log (p i j))

/-- **Unique report maximizing the gain guaranteed in every outcome.** Let $g_j$ be the
exponential of the original weighted log score for outcome $j$, and let $Z$ be their sum.
The common report $g/Z$ gains exactly $-\log Z$ at every outcome. No other strictly positive
normalized common report guarantees as much. This dividend is nonnegative and vanishes
exactly when all positive-weight forecasters already report the same distribution. No
probability model for the realized outcome is required.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, specifies log scoring.
The coalition guarantee and its equality conditions are proved here. -/
theorem optimum {I J : Type*} [Fintype I] [Fintype J] [Nonempty J] (w : I → ℝ) (p : I → J → ℝ)
    (wn : ∀ i, 0 ≤ w i) (wt : (∑ i, w i) = 1) (pos : ∀ i j, 0 < p i j)
    (unit : ∀ i, (∑ j, p i j) = 1) :
    let g := fun j => exp (∑ i, w i * log (p i j)); let Z := ∑ j, g j; let r := fun j => g j / Z
    (∀ j, 0 < r j) ∧ (∑ j, r j)=1 ∧ (∀ j, gain w p r j= -log Z) ∧
      (∀ s : J → ℝ, (∀ j, 0 < s j) → (∑ j, s j)=1 →
        ((∀ j, -log Z ≤ gain w p s j) ↔ s=r)) ∧ 0 ≤ -log Z ∧
      (-log Z=0 ↔ ∀ i, 0 < w i → ∀ j, p i j=r j) := by
  classical
  intro g Z r
  have gp j : 0 < g j := exp_pos _
  have zp : 0 < Z := sum_pos (fun j _ => gp j) univ_nonempty
  have rp j : 0 < r j := div_pos (gp j) zp
  have total : (∑ j, r j)=1 := by dsimp [r]; rw [← sum_div]; exact div_self zp.ne'
  have equal j : gain w p r j= -log Z := by simp [gain, r, g, log_div (gp j).ne' zp.ne']
  have geom j : g j ≤ ∑ i, w i * p i j := by
    have H i := log_le_sub_one_of_pos (div_pos (pos i j) (gp j))
    have ineq := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (H i) (wn i))
    simp only [log_div (pos _ _).ne' (gp _).ne', mul_sub, sum_sub_distrib,
      ← sum_mul, wt, one_mul,
      mul_one,← mul_div_assoc,← sum_div] at ineq
    have lg : log (g j)=∑ i, w i * log (p i j) := log_exp _
    have h : 1 ≤ (∑ i, w i * p i j) / g j := by rw [lg] at ineq; linarith
    simpa using (le_div_iff₀ (gp j)).mp h
  have mass : (∑ j,∑ i, w i * p i j)=1 := by
    rw [sum_comm]; simp_rw [← mul_sum, unit, mul_one]; exact wt
  have small : Z ≤ 1 := (sum_le_sum fun j _ => geom j).trans_eq mass
  refine ⟨rp, total, equal, ?_, neg_nonneg.mpr (log_nonpos zp.le small), ?_⟩
  · intro s sp st; constructor
    · intro guar; have le j : r j ≤ s j := by
        have h := guar j; rw [← equal j] at h; change log (r j) - _ ≤ log (s j) - _ at h
        exact (log_le_log_iff (rp j) (sp j)).1 (by linarith)
      funext j
      exact ((sum_eq_sum_iff_of_le (fun i _ => le i)).1 (total.trans st.symm) j (mem_univ _)).symm
    · rintro rfl j; exact (equal j).ge
  · constructor
    · intro zero i wi j
      have ze : Z=1 := by rw [← exp_log zp]; simp [show log Z=0 by linarith]
      have tight := (sum_eq_sum_iff_of_le (fun j _ => geom j)).1 (ze.trans mass.symm) j (mem_univ _)
      have diff k := log_le_sub_one_of_pos (div_pos (pos k j) (gp j))
      have bal : (∑ k, w k * log (p k j / g j))=∑ k, w k * (p k j / g j - 1) := by
        simp only [log_div (pos _ _).ne' (gp _).ne', mul_sub, sum_sub_distrib,
      ← sum_mul, wt, one_mul,
          mul_one,← mul_div_assoc,← sum_div,← tight, div_self (gp j).ne', sub_self]
        simp [g]
      have e := (sum_eq_sum_iff_of_le (fun k _ =>
        mul_le_mul_of_nonneg_left (diff k) (wn k))).1 bal i (mem_univ _)
      have same : p i j / g j=1 := by
        by_contra neq
        have lt := log_lt_sub_one_of_pos (div_pos (pos i j) (gp j)) neq
        exact (mul_lt_mul_of_pos_left lt wi).ne e
      dsimp only [r]; rw [ze, div_one]; exact (div_eq_one_iff_eq (gp j).ne').mp same
    · intro agree; obtain ⟨j⟩ := ‹Nonempty J›
      have h i : w i * log (p i j)=w i * log (r j) := by
        rcases (wn i).eq_or_lt with z|h
        · simp [← z]
        · rw [agree i h j]
      have e := equal j; dsimp [gain] at e
      simp_rw [h,← sum_mul, wt, one_mul, sub_self] at e; exact e.symm

end MathlibExt.GameTheory.PooledLogDividend
