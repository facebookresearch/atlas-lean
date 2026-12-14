/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Incentive scales for a lottery paying one forecasting prize -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BalancedScorePrize
open Finset

/-- **Equal deductions for score-linked prize shares.** Each of $n≥2$ contestants has a
baseline share $b_i$ and a nonnegative reward scale $g_i$. On a vector of normalized
scores $s_i∈[0,1]$, credit contestant $i$ with $g_is_i$ and finance that amount by equal
deductions from the other $n-1$ shares. This rule is evaluated at each realized outcome.
A report by one contestant changes only that contestant's input score.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, gives examples of
proper forecast scores. The fixed-prize redistribution is defined here. -/
def share {I : Type*} [Fintype I] [DecidableEq I] (b g s : I → ℝ) (i : I) :=
  b i + g i * s i - (∑ j ∈ univ.erase i, g j * s j) / ((Fintype.card I : ℝ) - 1)

/-- **Exact feasible scales for a balanced score prize.** Fix at least two contestants and
nonnegative reward scales $g_i$. Every score vector in the whole unit cube gives nonnegative shares
summing to one exactly when the baselines sum to one and each baseline covers the sum of the other
scales divided by $n-1$. Consequently some feasible baseline exists exactly when the scales sum to
at most one. A change to one's own score with other scores fixed changes one's winning probability
by its scale times the score change. (Informally, by linearity of expectation a positive scale then
ranks one's reports by expected own score; this consequence is not formalized here.) The cube
condition is distribution free and may be stronger than testing only score vectors realized by a
particular scoring rule.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Corollary 16.3.7, p. 295, concerns proper
scoring. The one-prize feasibility and incentive identities are proved here. -/
theorem feasible {I : Type*} [Fintype I] [DecidableEq I] (g : I → ℝ) (nn : ∀ i, 0 ≤ g i)
    (many : 2 ≤ Fintype.card I) :
    let n : ℝ := Fintype.card I; let L := fun i => (∑ j ∈ univ.erase i, g j) / (n - 1)
    let ok := fun b : I → ℝ => ∀ s : I → ℝ, (∀ i, s i ∈ Set.Icc 0 1) →
      (∑ i, share b g s i)=1 ∧ ∀ i, 0 ≤ share b g s i
    (∀ b, ok b ↔ (∑ i, b i)=1 ∧ ∀ i, L i ≤ b i) ∧
      ((∃ b, ok b) ↔ (∑ i, g i) ≤ 1) ∧
      ∀ b s t i, (∀ j, j ≠ i → s j=t j) → share b g t i - share b g s i=g i * (t i - s i) := by
  classical
  intro n L ok; have n2 : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast many
  have den : 0 < n - 1 := by linarith
  have others (x : I → ℝ) (i) : (∑ j ∈ univ.erase i, x j)=(∑ j, x j) - x i := by
    linarith [sum_erase_add univ x (mem_univ i)]
  have total (x : I → ℝ) : (∑ i, (∑ j ∈ univ.erase i, x j) / (n - 1))=∑ i, x i := by
    simp_rw [others,← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ]
    change (n * (∑ i, x i) - (∑ i, x i)) / (n - 1)=_; field_simp
  have balance b s : (∑ i, share b g s i)=∑ i, b i := by
    dsimp [share]; change (∑ i, (b i + g i * s i - (∑ j ∈ univ.erase i, g j * s j) / (n - 1)))=_
    rw [sum_sub_distrib, sum_add_distrib, total (fun i => g i * s i)]; ring
  have iff b : ok b ↔ (∑ i, b i)=1 ∧ ∀ i, L i ≤ b i := by
    constructor
    · intro h; have m := (h (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)).1
      refine ⟨(balance ..).symm.trans m, ?_⟩; intro i
      let s := fun j : I => if j=i then (0 : ℝ) else 1
      have rangeS j : s j ∈ Set.Icc 0 1 := by dsimp [s]; split_ifs <;> constructor <;> norm_num
      have z := (h s rangeS).2 i
      have e : (∑ j ∈ univ.erase i, g j * s j)=∑ j ∈ univ.erase i, g j := by
        apply sum_congr rfl; intro j hj; simp [s, (mem_erase.mp hj).1]
      dsimp only [share] at z; rw [e, show s i=0 by simp [s], mul_zero, add_zero] at z
      exact sub_nonneg.mp z
    · rintro ⟨m, floor⟩ s hs; refine ⟨(balance b s).trans m, ?_⟩; intro i
      have le := sum_le_sum (s := univ.erase i) (fun j _ =>
        mul_le_of_le_one_right (nn j) (hs j).2)
      have cut := (div_le_div_of_nonneg_right le den.le).trans (floor i)
      dsimp [share]; linarith [mul_nonneg (nn i) (hs i).1]
  refine ⟨iff,⟨?_, ?_⟩, ?_⟩
  · rintro ⟨b, h⟩; obtain ⟨m, lb⟩ := (iff b).1 h
    exact (total g).symm.trans_le ((sum_le_sum (fun i _ => lb i)).trans_eq m)
  · intro h; let slack := (1 - (∑ j, g j)) / n
    have sn : 0 ≤ slack := div_nonneg (sub_nonneg.mpr h) (by linarith)
    refine ⟨fun i => L i + slack, (iff _).2 ⟨?_, fun i => by linarith⟩⟩
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ]; change (∑ i, L i) + n * slack=1
    rw [show (∑ i, L i)=(∑ i, g i) from total g]; dsimp [slack]; field_simp; ring
  · intro b s t i same
    have e : (∑ j ∈ univ.erase i, g j * t j)=∑ j ∈ univ.erase i, g j * s j := by
      apply sum_congr rfl; intro j hj; rw [same j (mem_erase.mp hj).1]
    dsimp [share]; rw [e]; ring

end MathlibExt.GameTheory.BalancedScorePrize
