/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Pairing two ranked bid lists before a possible withdrawal -/

@[expose] public section
namespace MathlibExt.GameTheory.BundleRankingDropout

/-- **Expected second-price receipts for a bundle with three fixed total bids.**
With probability $d$ one bidder becomes unavailable and the least favorable deletion
is used. Otherwise all three attend. The seller therefore gets the middle bid on a
full sale and the least bid on a disrupted sale. Both formulas include ties. The
three inputs are total additive bids on the bundle, not separate item prices.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns payoff
comparisons. The fixed bids and one-bidder disruption rule are specified here. -/
def revenue (d a b c : ℝ) :=
  let lo := min a (min b c); let hi := max a (max b c)
  (1 - d) * (a + b + c - lo - hi) + d * lo

/-- **A dropout changes which two bid rankings should be paired.** Each of two lots
has bids $0,x,1$ with $0<x<1$. Fix the first ordering and choose any of the six
permutations for the second before selling one bundle. For disruption probability
$0<d<1$, below $D=x/(x+\min(1,2x))$ only keeping the low pair and interchanging
the higher bids is optimal. Above $D$ only reversing the entire order works. At
$D$ both and only those pairings maximize expected receipts. When $x≤1/2$ the
switch occurs at exactly one third regardless of the middle bid; above one half
its location strictly exceeds one third. The other four pairings never tie.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
returns. The optimal pairing and its disruption threshold are derived here. -/
theorem pairing (x d : ℝ) (middle : x ∈ Set.Ioo 0 1) (risk : d ∈ Set.Ioo 0 1) :
    let g := min 1 (2 * x); let D := x / (x + g)
    let R : Fin 6 → ℝ := ![revenue d 0 (2 * x) 2, revenue d 0 (x + 1) (1 + x),
      revenue d x x 2, revenue d x (x + 1) 1, revenue d 1 x (1 + x), revenue d 1 (2 * x) 1]
    (∀ i, (∀ j, R j≤R i) ↔ (i=1 ∧ d≤D) ∨ (i=5 ∧ D≤d)) ∧
      ((D=1 / 3 ↔ x≤1 / 2) ∧ (1 / 3<D ↔ 1 / 2<x)) := by
  intro g D R; have xp := middle.1; have xu := middle.2; have dp := risk.1
  have dn := sub_pos.mpr risk.2
  have gp : 0<g := lt_min zero_lt_one (by positivity)
  have above : x<g := lt_min xu (by linarith)
  have den := add_pos xp gp
  let A := (1 - d) * (1 + x); let B := 1 - d + d * g
  have aa : R 1=A := by
    dsimp [R, revenue, A]; simp only [min_def, max_def]; split_ifs <;> nlinarith
  have bb : R 5=B := by
    dsimp [R, revenue, B, g]; simp only [min_def, max_def]; split_ifs <;> nlinarith
  have better : ∀ i : Fin 6, i≠1 → i≠5 → R i<A ∨ R i<B := by
    intro i ni nj; fin_cases i <;> try contradiction
    · left; dsimp [R, revenue, A]; simp only [min_def, max_def]; split_ifs <;>
        nlinarith [mul_pos dn (sub_pos.mpr xu), xp, xu]
    · right; dsimp [R, revenue, B]; simp only [min_def, max_def]; split_ifs <;>
        nlinarith [dp, dn, xp, xu, above, mul_pos dp (sub_pos.mpr above)]
    · right; dsimp [R, revenue, B]; simp only [min_def, max_def]; split_ifs <;>
        nlinarith [mul_pos dp (sub_pos.mpr above), xp, xu]
    · right; dsimp [R, revenue, B]; simp only [min_def, max_def]; split_ifs <;>
        nlinarith [mul_pos dp (sub_pos.mpr above), xp, xu]
  have compare : B≤A ↔ d≤D := by
    rw [le_div_iff₀ den]; dsimp [A, B]; constructor <;> intro h <;> nlinarith [h]
  have rev : A≤B ↔ D≤d := by
    rw [div_le_iff₀ den]; dsimp [A, B]; constructor <;> intro h <;> nlinarith [h]
  constructor
  · intro i; constructor
    · intro opt; by_cases one : i=1
      · exact Or.inl ⟨one, compare.1 (by simpa only [one, aa, bb] using opt 5)⟩
      by_cases last : i=5
      · exact Or.inr ⟨last, rev.1 (by simpa only [last, aa, bb] using opt 1)⟩
      rcases better i one last with h | h
      · exact False.elim (h.not_ge (by simpa only [aa] using opt 1))
      · exact False.elim (h.not_ge (by simpa only [bb] using opt 5))
    · intro win j; have cap : R j≤max A B := by
        by_cases l : j=1
        · rw [l, aa]; exact le_max_left ..
        by_cases u : j=5
        · rw [u, bb]; exact le_max_right ..
        rcases better j l u with h | h
        · exact h.le.trans (le_max_left ..)
        · exact h.le.trans (le_max_right ..)
      rcases win with ⟨rfl, h⟩|⟨rfl, h⟩
      · rw [aa]; rwa [max_eq_left (compare.2 h)] at cap
      · rw [bb]; rwa [max_eq_right (rev.2 h)] at cap
  · rcases le_total x (1 / 2) with l|h
    · have eq : g=2 * x := min_eq_right (by linarith only [l])
      have r : D=1 / 3 := (div_eq_iff den.ne').2 (by rw [eq]; ring)
      rw [r]; constructor <;> constructor <;> intro e <;> linarith only [e, l]
    · have eq : g=1 := min_eq_left (by linarith only [h])
      dsimp [D]; rw [div_eq_iff den.ne',
        lt_div_iff₀ den, eq]; constructor <;> constructor <;> intro e <;> linarith only [e, h]

end MathlibExt.GameTheory.BundleRankingDropout
