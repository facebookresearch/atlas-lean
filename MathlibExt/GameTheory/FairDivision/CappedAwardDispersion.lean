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

/-! # Dispersion of constrained equal awards -/

@[expose] public section
namespace MathlibExt.GameTheory.CappedAwardDispersion

open Finset

/-- **Constrained equal awards minimize every upper-tail total.** For finite nonnegative
claims $c_i$, fix a nonnegative level $u$ and estate $E=\sum_i\min(c_i,u)$. Compare any
allocation $x$ with this total and $0≤x_i≤c_i$. At every real threshold $s$, the sum of
excesses above $s$ is smallest for the capped awards $a_i=\min(c_i,u)$. Equivalently the
sum of awards truncated at $s$ is largest there. These comparisons also cover binding ties.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §11.2, pp. 199–200, defines constrained equal
awards; Exercise 11.a, p. 200, asks about consistency and monotonicity. The simultaneous
threshold comparison is proved here. -/
theorem upper_tails {I : Type*} [Fintype I] (c x : I → ℝ) (u : ℝ)
    (cap : ∀ i, x i ≤ c i) (budget : (∑ i, x i) = ∑ i, min (c i) u) (s : ℝ) :
    let a := fun i => min (c i) u
    (∑ i, max 0 (a i - s)) ≤ ∑ i, max 0 (x i - s) ∧ (∑ i, min (x i) s) ≤ ∑ i, min (a i) s := by
  intro a
  have idn (y : I → ℝ) : (∑ i, max 0 (y i - s)) + (∑ i, min (y i) s) = ∑ i, y i := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro i _
    rcases le_total (y i) s with le|le
    · rw [min_eq_left le, max_eq_left (sub_nonpos.mpr le), zero_add]
    · rw [min_eq_right le, max_eq_right (sub_nonneg.mpr le)]; ring
  change (∑ i, x i) = ∑ i, a i at budget
  have xx := idn x; have aa := idn a
  rcases le_total u s with le|le
  · have z (i) : max 0 (a i - s)=0 := max_eq_left (sub_nonpos.mpr ((min_le_right ..).trans le))
    simp_rw [z, sum_const_zero] at aa ⊢
    have pos := sum_nonneg (s := univ) (fun i _ => le_max_left 0 (x i - s))
    exact ⟨pos, by linarith⟩
  · have h (i) : min (x i) s ≤ min (a i) s := by
      apply le_min _ (min_le_right ..); apply le_min ((min_le_left ..).trans (cap i))
      exact (min_le_right ..).trans le
    have mass := sum_le_sum (s := univ) (fun i _ => h i); exact ⟨by linarith, mass⟩

/-- **Quantitative uniqueness for least squared awards.** For capped equal awards $a_i$ and
any real allocation $x_i$ on the same finite set of claimants below the same caps and with the
same total, the difference in the
sums of squares is at least $\sum_i(x_i-a_i)^2$. The surplus over this lower bound is twice
the sum of $(u-a_i)(a_i-x_i)$. Equality of the squared objectives forces identical awards.
Nonnegative awards are the bankruptcy case; the identity needs no sign assumption on $u$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §11.2, pp. 199–200, defines the capped awards.
The remainder, displacement bound and quadratic uniqueness are proved here. -/
theorem square_loss {I : Type*} [Fintype I] (c x : I → ℝ) (u : ℝ) (hc : ∀ i, x i ≤ c i)
    (mass : (∑ i, x i) = ∑ i, min (c i) u) :
    let a := fun i => min (c i) u
    let D := (∑ i, (x i) ^ 2) - (∑ i, (a i) ^ 2)
    D=(∑ i, (x i - a i) ^ 2) + 2*∑ i, (u - a i) * (a i - x i) ∧
      (∑ i, (x i - a i) ^ 2) ≤ D ∧ (D=0 ↔ x=a) := by
  intro a D
  have remainder (i) : 0 ≤ (u - a i) * (a i - x i) := by
    dsimp [a]; rcases le_total (c i) u with h | h
    · rw [min_eq_left h]; exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hc i))
    · rw [min_eq_right h, sub_self, zero_mul]
  have zero : (∑ i, 2 * u * (x i - a i))=0 := by
    rw [← mul_sum, sum_sub_distrib]; change 2 * u * ((∑ i, x i) - (∑ i, min (c i) u))=0
    rw [mass, sub_self, mul_zero]
  have eq : D=(∑ i, (x i - a i) ^ 2) + 2*∑ i, (u - a i) * (a i - x i) := by
    dsimp [D]; rw [← sum_sub_distrib, mul_sum,← sum_add_distrib]
    have h := sum_congr (show (univ : Finset I) = univ from rfl) (fun i _ =>
      (show (x i) ^ 2 - (a i) ^ 2 = (x i - a i) ^ 2+
         2 * ((u - a i) * (a i - x i)) + 2 * u * (x i - a i) by ring))
    rw [sum_add_distrib, zero, add_zero] at h; exact h
  have bound : (∑ i, (x i - a i) ^ 2) ≤ D := by
    rw [eq]; linarith [sum_nonneg (s := univ) (fun i _ => remainder i)]
  refine ⟨eq, bound, ?_⟩; constructor
  · intro z; funext i
    have le := single_le_sum (s := univ) (fun j _ => sq_nonneg (x j - a j)) (mem_univ i)
    nlinarith [sq_nonneg (x i - a i)]
  · rintro rfl; dsimp [D]; ring

end MathlibExt.GameTheory.CappedAwardDispersion
