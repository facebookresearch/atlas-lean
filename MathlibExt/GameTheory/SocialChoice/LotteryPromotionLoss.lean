/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-! # A large loss of maximal-lottery mass under upward promotions -/

@[expose] public section
namespace MathlibExt.GameTheory.LotteryPromotionLoss

/-- **Majority margin after promoting only candidate zero.** With $m≥1$, start with
$m+1$ copies each of $012,120$ and two of $201$. Add $n$ pairs of opposite ballots
$102,201$. On $j≤n$ of the $102$ ballots, swap the first two names to obtain $012$.
The entry is support for the first candidate over the second, less reverse support;
each ballot in the profile is a strict complete order, and no comparison between
one and two changes as zero is promoted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns ranked
profiles. The promotion family and signed margins are defined here. -/
def margin (m n j : ℕ) (i k : Fin 3) : ℝ :=
  let a : Fin 3 → ℕ := ![0, 1, 2]; let b : Fin 3 → ℕ := ![2, 0, 1]
  let c : Fin 3 → ℕ := ![1, 2, 0]; let d : Fin 3 → ℕ := ![1, 0, 2]
  let cmp := fun (r : Fin 3 → ℕ) => if r i<r k then (1 : ℝ) else if r k<r i then -1 else 0
  (m + 1 + (j : ℝ)) * cmp a + (m + 1 : ℝ) * cmp b + (2 + (n : ℝ)) * cmp c + ((n : ℝ) - j) * cmp d

/-- **A vanishing share of upward promotions can reverse near certainty.** On a strict
three-cycle use the maximal-lottery formula: each candidate receives its opposite
winning margin divided by the sum of the three margins. For every positive tolerance
one can choose a finite electorate and promote zero on a positive fraction *below* the
tolerance of the $n$ eligible ballots. Its lottery probability falls from above one
minus the tolerance to below the tolerance. The other two directed margins remain
unchanged and every win keeps its direction. Thus the reversal needs neither a change
of majority tournament nor promotions on an appreciable share of the electorate.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns voting
on rankings. The small-fraction promotion construction is proved here. -/
theorem collapse (e : ℝ) (ep : 0 < e) :
    let prob := fun m n j => let A := margin m n j
      A 1 2 / (A 0 1 + A 1 2 + A 2 0)
    ∃ m n j : ℕ, 0<m ∧ 0<j ∧ j≤n ∧ (j : ℝ)<e * n ∧
      0<margin m n 0 0 1 ∧ margin m n 0 0 1 < margin m n j 0 1 ∧
      0<margin m n j 1 2 ∧ margin m n j 1 2=margin m n 0 1 2 ∧
      0<margin m n j 2 0 ∧ margin m n j 2 0=margin m n 0 2 0 ∧
      1 - e<prob m n 0 ∧ prob m n j<e := by
  intro prob
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / e); have step := (div_lt_iff₀ ep).1 hm
  have mp : 0<m := by by_contra! h; norm_num [show m=0 by omega] at step
  obtain ⟨j, hj⟩ := exists_nat_gt ((m : ℝ) / e); have rise := (div_lt_iff₀ ep).1 hj
  have jr : (0 : ℝ)<j := (div_pos (show (0 : ℝ)<m by exact_mod_cast mp) ep).trans hj
  have jp : 0<j := by exact_mod_cast jr
  obtain ⟨n, hn⟩ := exists_nat_gt (max (j : ℝ) ((j : ℝ) / e))
  have le := lt_of_le_of_lt (le_max_left ..) hn; have nj : j<n := by exact_mod_cast le
  have ratio := (div_lt_iff₀ ep).1 (lt_of_le_of_lt (le_max_right ..) hn)
  have tally (r : ℕ) : margin m n r 0 1=2 * (1 + (r : ℝ)) ∧ margin m n r 1 2=2 * m ∧
      margin m n r 2 0=2 := by norm_num [margin]; constructor <;> ring_nf; simp
  have mass r : prob m n r=(m : ℝ) / ((m : ℝ) + 2 + r) := by
    dsimp only [prob]; rw [(tally r).1, (tally r).2.1, (tally r).2.2]; field_simp; ring
  refine ⟨m, n, j, mp, jp, nj.le, by linarith only [ratio], ?_⟩
  rw [(tally 0).1, (tally j).1, (tally 0).2.1, (tally j).2.1, (tally 0).2.2, (tally j).2.2,
    mass, mass]; push_cast
  have mj : (0 : ℝ)<j := by exact_mod_cast jp
  have mm : (0 : ℝ)<m := by exact_mod_cast mp
  refine ⟨by norm_num, by linarith, by positivity, rfl, by norm_num, rfl, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]; nlinarith only [step, ep]
  · rw [div_lt_iff₀ (by positivity)]; nlinarith only [rise, ep, mul_pos mm ep]

end MathlibExt.GameTheory.LotteryPromotionLoss
