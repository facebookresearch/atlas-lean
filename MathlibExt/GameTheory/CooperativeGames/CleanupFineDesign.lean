/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # When joint cleanup survives transferable coalition deviations -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CleanupFineDesign
open Finset

/-- **Coalition expense at a common compliance threshold.** On a finite roster each
firm $i$ chooses nonnegative cleanup $x_i$ within its own capacity. Its effort costs
$c_i x_i^2/2$, with positive coefficient $c_i$. If total effort falls strictly below
the public target $T$, each member owes its own nonnegative fine $f_i$ in addition to
costs. Otherwise no one pays a fine. For a coalition $S$ sum only its members' bills;
payments internal to the coalition cancel. The empty coalition has expense zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares a group's
worth with individual shares. The compliance test and expenses are specified here. -/
def bill {I : Type*} [Fintype I] (c f : I → ℝ) (T : ℝ) (S : Finset I) (x : I → ℝ) :=
  ∑ i ∈ S, (c i * (x i) ^ 2 / 2 + if (∑ j, x j)<T then f i else 0)

/-- **There are two sources of coalitional savings at an exactly met cleanup target.**
Use a finite, possibly empty roster with positive quadratic cost coefficients,
nonnegative individual fines, and a nonnegative capacity for each firm. An initial
feasible plan meets the target exactly. A feasible least-cost compliant plan is given
as an input; it need not be unique. Consider every coalition, including the entire
roster, and every capacity-feasible change leaving nonmembers fixed. The largest
reduction in its aggregate bill is the larger of the excess cost of the initial plan
over the benchmark and the sum of the positive individual excesses of effort cost
over fine. The former is attainable by reallocating effort. If the latter is strictly
larger, the firms with positive excesses attain it by stopping their effort together.
Transfers within each deviating group are permitted; gains refer to the group total.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares joint and
standalone values. The maximum saving over both kinds of deviation is derived here. -/
theorem savings {I : Type*} [Fintype I] (c h f x e : I → ℝ)
    (data : ∀ i, 0 < c i ∧ 0 ≤ f i) (bx : ∀ i, x i ∈ Set.Icc 0 (h i))
    (be : ∀ i, e i ∈ Set.Icc 0 (h i)) (meets : (∑ i, x i) ≤ ∑ i, e i)
    (planner : ∀ y : I → ℝ, (∀ i, y i ∈ Set.Icc 0 (h i)) → (∑ i, x i)≤∑ i, y i →
      (∑ i, c i * (e i) ^ 2 / 2)≤∑ i, c i * (y i) ^ 2 / 2) :
    let T := ∑ i, x i
    let gap := (∑ i, c i * (x i) ^ 2 / 2) - (∑ i, c i * (e i) ^ 2 / 2)
    let W := ∑ i, max 0 (c i * (x i) ^ 2 / 2 - f i)
    IsGreatest {g : ℝ | ∃ S : Finset I,∃ y : I → ℝ, (∀ i, y i ∈ Set.Icc 0 (h i)) ∧
      (∀ i, i ∉ S → y i=x i) ∧ bill c f T S x - bill c f T S y=g} (max gap W) := by
  classical
  intro T gap W; let k := fun i t => c i * t ^ 2 / 2
  have kn i t : 0≤k i t := div_nonneg (mul_nonneg (data i).1.le (sq_nonneg _)) (by norm_num)
  have noFine S (z : I → ℝ) (ok : T≤∑ i, z i) : bill c f T S z=∑ i ∈ S, k i (z i) := by
    simp [bill, k, not_lt.mpr ok]
  have start S := noFine S x le_rfl
  have whole := planner x bx le_rfl; have gp : 0≤gap := sub_nonneg.mpr whole
  let B := univ.filter (fun i => f i<k i (x i))
  have inside i : i ∈ B ↔ f i<k i (x i) := by simp [B]
  have mass : (∑ i ∈ B, (k i (x i) - f i))=W := by
    dsimp [B, W]; rw [sum_filter]; apply sum_congr rfl; intro i _; dsimp [k]; split_ifs with h
    · rw [max_eq_right (sub_nonneg.mpr h.le)]
    · rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]
  constructor
  · rcases le_or_gt W gap with low|big
    · rw [max_eq_left low]; refine ⟨univ, e, be, by simp, ?_⟩; rw [start, noFine _ _ meets]
    · rw [max_eq_right big.le]; let y := fun i => if i ∈ B then 0 else x i
      have miss : (∑ i, y i)<T := by
        have ex : B.Nonempty := by
          by_contra! emp; rw [emp, sum_empty] at mass; linarith only [mass, big, gp]
        obtain ⟨i, hi⟩ := ex; have xi : 0<x i := by
          by_contra! no; have z := le_antisymm no (bx i).1; have v := (inside i).1 hi
          dsimp [k] at v; rw [z] at v; nlinarith only [v, (data i).2]
        apply sum_lt_sum (s := univ) (fun j _ => ?_) ⟨i, mem_univ i, by simpa [y, hi] using xi⟩
        dsimp [y]; split_ifs <;> first | exact (bx j).1 | exact le_rfl
      refine ⟨B, y, ?_, fun i ni => by simp [y, ni], ?_⟩
      · intro i; dsimp [y]; split_ifs
        · exact ⟨le_rfl, (bx i).1.trans (bx i).2⟩
        · exact bx i
      · rw [start,← mass]; dsimp [bill]; rw [← sum_sub_distrib]
        apply sum_congr rfl; intro i hi; simp [y, hi, miss, k]
  · rintro g ⟨S, y, legal, other, rfl⟩; rw [start]; by_cases fail : (∑ i, y i)<T
    · apply le_trans _ (le_max_right ..); dsimp [bill]; rw [← sum_sub_distrib]
      calc
        _ ≤ ∑ i ∈ S, max 0 (k i (x i) - f i) := by
          apply sum_le_sum; intro i _; rw [ite_eq_left fail]; have n := kn i (y i)
          dsimp [k] at n ⊢; exact le_trans (by linarith only [n]) (le_max_right ..)
        _ ≤ W := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_left ..)
    · apply le_trans _ (le_max_left ..); rw [noFine _ _ (le_of_not_gt fail),← sum_sub_distrib]
      have all : (∑ i ∈ S, (k i (x i) - k i (y i)))=∑ i, (k i (x i) - k i (y i)) := by
        apply sum_subset (subset_univ _); intro i _ ni; rw [other i ni, sub_self]
      rw [all, sum_sub_distrib]; exact sub_le_sub_left (planner y legal (le_of_not_gt fail)) _

end MathlibExt.GameTheory.CleanupFineDesign
