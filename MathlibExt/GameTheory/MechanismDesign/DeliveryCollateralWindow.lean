/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Two-sided delivery collateral for a prescribed coverage mass -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DeliveryCollateralWindow
open Finset

/-- **States in which both parties honor a fixed-price forward sale.** The contract price
is $K$ and the public spot price in state $i$ is $s_i$. Buying elsewhere saves $K-s_i$;
selling elsewhere earns $s_i-K$. A defaulter forfeits its own deposit, $x$ for the buyer
and $y$ for the seller. Count a state as protected if neither has a strictly profitable
unilateral default. Spot alternatives have no transaction cost.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
actions. The two-sided delivery guarantee is defined here. -/
def protectedStates {I : Type*} [Fintype I] (s : I → ℝ) (K x y : ℝ) :=
  univ.filter fun i => K - x ≤ s i ∧ s i ≤ K + y

/-- **Cheapest deposits for a required mass of deliveries.** Give observed spot prices
nonnegative weights and require a positive covered mass at most their total. For every
pair of observed endpoints $a≤b$ covering that mass, form deposits $\max(0,K-a)$ and
$\max(0,b-K)$. The minimum financing bill is the least weighted cost of these pairs,
where each party's financing price is strictly positive. Every minimizing pair of
deposits, even one chosen from arbitrary nonnegative reals, is obtained from such
endpoints. This also covers spot prices all on one side of the strike and repeated prices.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, tests deviations.
The observed-price window characterization and least collateral bill are proved here. -/
theorem leastBill {I : Type*} [Fintype I] [Nonempty I] (s p : I → ℝ) (K m a b : ℝ)
    (nn : ∀ i, 0 ≤ p i) (pa : 0 < a) (pb : 0 < b) (target : 0 < m ∧ m ≤ ∑ i, p i) :
    let mass := fun S : Finset I => ∑ i ∈ S, p i
    let good := fun x y => 0 ≤ x ∧ 0 ≤ y ∧ m ≤ mass (protectedStates s K x y)
    let W := (univ : Finset (I × I)).filter fun e => s e.1 ≤ s e.2 ∧
      m ≤ mass (univ.filter fun i => s e.1 ≤ s i ∧ s i ≤ s e.2)
    let X := fun e : I × I => max 0 (K - s e.1); let Y := fun e : I × I => max 0 (s e.2 - K)
    let cost := fun e => a * X e + b * Y e
    ∃ z, IsLeast {c | ∃ e ∈ W, cost e=c} z ∧ IsLeast {c | ∃ x y, good x y ∧ a * x + b * y=c} z ∧
      ∀ x y, good x y → (a * x + b * y=z ↔ ∃ e ∈ W, cost e=z ∧ x=X e ∧ y=Y e) := by
  classical
  intro mass good W X Y cost
  have mono {S T : Finset I} (st : S ⊆ T) : mass S ≤ mass T :=
    sum_le_sum_of_subset_of_nonneg st (fun i _ _ => nn i)
  obtain ⟨l, _, lower⟩ := exists_min_image (univ : Finset I) s univ_nonempty
  obtain ⟨h, _, upper⟩ := exists_max_image (univ : Finset I) s univ_nonempty
  have all : (univ.filter fun i => s l ≤ s i ∧ s i ≤ s h)=univ := by
    ext i; simp [lower i (mem_univ _), upper i (mem_univ _)]
  have non : W.Nonempty :=
    ⟨(l, h), mem_filter.mpr ⟨mem_univ _, lower h (mem_univ _), by rw [all]; exact target.2⟩⟩
  obtain ⟨e, em, best⟩ := exists_min_image W cost non
  have supplies t (inside : t ∈ W) : good (X t) (Y t) := by
    obtain ⟨_, enough⟩ := (mem_filter.mp inside).2
    refine ⟨le_max_left .., le_max_left .., enough.trans (mono ?_)⟩
    intro i hit; obtain ⟨lo, hi⟩ := (mem_filter.mp hit).2; apply mem_filter.mpr
    exact ⟨mem_univ _, by dsimp [X, Y]; constructor <;>
      linarith [le_max_right 0 (K - s t.1), le_max_right 0 (s t.2 - K)]⟩
  have extract x y (ok : good x y) : ∃ t ∈ W, X t ≤ x ∧ Y t ≤ y := by
    let S := protectedStates s K x y
    have ne : S.Nonempty := by
      by_contra! empty; have v := ok.2.2; change m ≤ mass S at v; rw [empty] at v
      simp [mass] at v; linarith [target.1]
    obtain ⟨i, mem, low⟩ := exists_min_image S s ne; obtain ⟨j, mj, hi⟩ := exists_max_image S s ne
    have sub : S ⊆ univ.filter fun t => s i ≤ s t ∧ s t ≤ s j := fun t ht =>
      mem_filter.mpr ⟨mem_univ _, low t ht, hi t ht⟩
    have bounds := (mem_filter.mp mem).2; have ends := (mem_filter.mp mj).2
    refine ⟨(i, j), mem_filter.mpr ⟨mem_univ _, low j mj, ok.2.2.trans (mono sub)⟩, ?_, ?_⟩
    · exact max_le ok.1 (by linarith [bounds.1])
    · exact max_le ok.2.1 (by linarith [ends.2])
  refine ⟨cost e,⟨⟨e, em, rfl⟩, by rintro _ ⟨t, tm, rfl⟩; exact best t tm⟩, ?_, ?_⟩
  · refine ⟨⟨X e, Y e, supplies e em, rfl⟩, ?_⟩; rintro _ ⟨x, y, ok, rfl⟩
    obtain ⟨t, tm, xx, yy⟩ := extract x y ok
    exact (best t tm).trans (add_le_add (mul_le_mul_of_nonneg_left xx pa.le)
      (mul_le_mul_of_nonneg_left yy pb.le))
  · intro x y ok; constructor
    · intro eq; obtain ⟨t, tm, xx, yy⟩ := extract x y ok; have le := best t tm
      change _ ≤ a * X t + b * Y t at le
      have sameX : x=X t := by
        by_contra ne
        nlinarith only [eq, le, mul_pos pa (sub_pos.mpr (lt_of_le_of_ne xx (Ne.symm ne))),
          mul_nonneg pb.le (sub_nonneg.mpr yy)]
      have sameY : y=Y t := by
        rw [sameX] at eq; by_contra ne
        nlinarith only [eq, le, mul_pos pb (sub_pos.mpr (lt_of_le_of_ne yy (Ne.symm ne)))]
      exact ⟨t, tm, by simpa only [sameX, sameY] using eq, sameX, sameY⟩
    · rintro ⟨t, _, v, rfl, rfl⟩; exact v

end MathlibExt.GameTheory.DeliveryCollateralWindow
