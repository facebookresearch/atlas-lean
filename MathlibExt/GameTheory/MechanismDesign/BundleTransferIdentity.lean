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

/-! # The receipt–welfare tradeoff for two additive bids -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BundleTransferIdentity
open Finset

/-- **Separate auction totals for a partition of items.** The map $h$ assigns each item to
one lot. Each of two buyers bids its total additive value on each lot. A lot realizes the
larger of its two bids as welfare, and the smaller as seller receipts. Empty lots make no
contribution. Prices, receipts and welfare here refer to these fixed truthful bids.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2, p. 237, gives the second
price. This paired aggregate notation is defined here. -/
def totals {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] (h : I → J) (a b : I → ℝ) :=
  let A := fun j => ∑ i ∈ univ.filter (fun i => h i=j), a i
  let B := fun j => ∑ i ∈ univ.filter (fun i => h i=j), b i
  ((∑ j, max (A j) (B j)), (∑ j, min (A j) (B j)))

/-- **Exact transfer from welfare to seller receipts.** For two nonnegative additive bidders,
merging items into arbitrary lots increases total second-price receipts by exactly the
welfare lost relative to selling items one at a time. Twice either difference equals the
sum of absolute item bid gaps minus the sum of absolute aggregate lot gaps. Equality of
receipts holds precisely when each lot has a weak common winner across its items; different
lots can have different winners. Tied items do not constrain that choice.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 8.9, pp. 167–168, compares itemwise
auctions in an example. The partition identity and equality test are proved here. -/
theorem partition {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] (h : I → J) (a b : I → ℝ) :
    let d := fun i => a i - b i; let F := fun j => univ.filter (fun i => h i=j)
    let W := (∑ i, max (a i) (b i)) - (totals h a b).1
    let R := (totals h a b).2 - (∑ i, min (a i) (b i))
    W=R ∧ 2 * R=(∑ i,|d i|)-∑ j,|∑ i ∈ F j, d i| ∧ 0 ≤ R ∧
      (R=0 ↔ ∀ j, (∀ i ∈ F j, 0 ≤ d i) ∨ (∀ i ∈ F j, d i ≤ 0)) := by
  intro d F W R
  let A := fun j => ∑ i ∈ F j, a i; let B := fun j => ∑ i ∈ F j, b i
  let m := fun j => ∑ i ∈ F j, min (a i) (b i)
  let v := fun j => min (A j) (B j) - m j
  have row (f : I → ℝ) : (∑ j,∑ i ∈ F j, f i) = ∑ i, f i := sum_fiberwise ..
  have rv : R = ∑ j, v j := by dsimp only [v]; rw [sum_sub_distrib]; dsimp only [m]; rw [row]; rfl
  have al j : m j ≤ A j := sum_le_sum (fun i _ => min_le_left ..)
  have bl j : m j ≤ B j := sum_le_sum (fun i _ => min_le_right ..)
  have nn j : 0 ≤ v j := sub_nonneg.mpr (le_min (al j) (bl j))
  have wm : W=R := by
    have id (x y : ℝ) : max x y + min x y=x + y := by grind
    have lot := congrArg (fun f : J → ℝ => ∑ j, f j) (funext (fun j => id (A j) (B j)))
    have item := congrArg (fun f : I → ℝ => ∑ i, f i) (funext (fun i => id (a i) (b i)))
    simp only [sum_add_distrib] at lot item; dsimp [A, B] at lot; rw [row, row] at lot
    dsimp [W, R, totals, F] at *; linarith
  have absid (x y : ℝ) : |x - y| = max x y - min x y := by grind
  have pair (j) : |∑ i ∈ F j, d i| = max (A j) (B j) - min (A j) (B j) := by
    dsimp [d, A, B]; rw [sum_sub_distrib, absid]
  refine ⟨wm, ?_, rv ▸ sum_nonneg (fun j _ => nn j), ?_⟩
  · simp_rw [pair]; dsimp only [d]; simp_rw [absid, sum_sub_distrib]
    dsimp [W, R, totals, A, B, F] at *; linarith
  · rw [rv, sum_eq_zero_iff_of_nonneg (fun j _ => nn j)]; simp only [mem_univ, true_implies]
    have same (j) (f : I → ℝ) (le : ∀ i, min (a i) (b i) ≤ f i) :
        (∑ i ∈ F j, f i)=m j ↔ ∀ i ∈ F j, f i=min (a i) (b i) := by
      rw [← sub_eq_zero]; dsimp [m]
      rw [← sum_sub_distrib, sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (le i))]
      simp only [sub_eq_zero]
    apply forall_congr'; intro j
    have aa := same j a (fun _ => min_le_left ..); have bb := same j b (fun _ => min_le_right ..)
    change A j=m j ↔ _ at aa; change B j=m j ↔ _ at bb
    dsimp only [v, d]; constructor
    · intro zero; rcases le_total (A j) (B j) with le|le
      · rw [min_eq_left le, sub_eq_zero] at zero
        exact Or.inr fun i hi => by grind [(aa.mp zero) i hi]
      · rw [min_eq_right le, sub_eq_zero] at zero
        exact Or.inl fun i hi => by grind [(bb.mp zero) i hi]
    · rintro (le|le)
      · have eq := bb.mpr (fun i hi => by grind [le i hi]); grind [al j, bl j]
      · have eq := aa.mpr (fun i hi => by grind [le i hi]); grind [al j, bl j]

/-- **Premium for merging two lots.** If the two lots have opposite signed bid gaps of
magnitudes $g,h$, the seller gains $\min(g,h)$ upon combining them. With concordant gaps
the premium is zero. In either case the premium is half the triangle-inequality slack for
the two gaps, with no change when either is tied.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2, p. 237, gives the price in
one lot. The two-lot cancellation formula is proved here. -/
theorem merge (a b c d : ℝ) : let g := a - b; let h := c - d
    min (a + c) (b + d) - min a b - min c d = if 0 ≤ g * h then 0 else min |g| |h| := by
  intro g h; dsimp [g, h]; simp only [abs, max_def, min_def]; split_ifs <;> nlinarith

end MathlibExt.GameTheory.BundleTransferIdentity
