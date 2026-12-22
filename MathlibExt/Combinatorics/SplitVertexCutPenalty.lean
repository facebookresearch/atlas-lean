/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# A consistency price for a split cut vertex

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, cut scores, pp. 31–32. Vadhan scores a cut by its crossing edges. The two-copy penalty,
local improvement and sharp uniform price are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.SplitVertexCutPenalty
open Finset
variable {I : Type*} [Fintype I]

/-- **Difference between placing a vertex on side one and on side zero.** For a fixed
neighbor coloring, neighbors on side zero contribute their weight positively and neighbors
on side one negatively. Constants independent of the vertex placement can be discarded.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, cut scores, pp. 31–32. Vadhan counts the edges crossing a cut. The signed gain for one
shard of a weighted vertex is defined here. -/
noncomputable def margin (w : I → ℝ) (side : I → Bool) := ∑ i,if side i then -w i else w i

/-- **Exact premium of splitting one cut vertex, and the uniform consistency price.**
Two copies have margins $a,b$ for changing their own side from zero to one. With a
nonnegative charge $c$ for unequal sides, benign agreement of the preferred sides gives
no premium. Opposite preferences improve the score by the smaller absolute margin minus
$c$, floored at zero. For finite disjoint supports of nonnegative weights this yields the
sharp least charge preventing improvement at every neighbor coloring: the smaller total
weight of the two supports. A tie at that charge need not enforce a unique optimizer.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, cut scores, pp. 31–32. Vadhan uses crossing counts for a cut. The split-vertex
maximization and the uniform penalty certificate are proved here. -/
theorem premium (w v : I → ℝ) (nn : ∀ i, 0 ≤ w i ∧ 0 ≤ v i) (dis : ∀ i, w i = 0 ∨ v i = 0)
    (c : ℝ) (pc : 0 ≤ c) :
    let Δ := fun a b : ℝ ↦ max (max 0 (a+b)) (max (a-c) (b-c))-max 0 (a+b)
    (∀ a b,Δ a b=if 0 ≤ a*b then 0 else max 0 (min |a| |b|-c)) ∧
      ((∀ side,Δ (margin w side) (margin v side)=0) ↔ min (∑ i,w i) (∑ i,v i) ≤ c) := by
  classical
  intro Δ
  have localPrice (a b : ℝ) : Δ a b=if 0 ≤ a*b then 0 else max 0 (min |a| |b|-c) := by
    dsimp only [Δ]; rcases le_total 0 a with p|p <;> rcases le_total 0 b with q|q
    · rw [ite_eq_left (mul_nonneg p q)]
      simp only [max_def]; split_ifs <;> linarith
    · by_cases z : 0 ≤ a*b
      · rw [ite_eq_left z]; have zero : a=0 ∨ b=0 :=
          mul_eq_zero.mp (le_antisymm (mul_nonpos_of_nonneg_of_nonpos p q) z)
        rcases zero with rfl|rfl <;> simp only [max_def] <;> split_ifs <;> linarith
      · rw [ite_eq_right z,abs_of_nonneg p,abs_of_nonpos q]
        simp only [min_def,max_def]; split_ifs <;> linarith
    · by_cases z : 0 ≤ a*b
      · rw [ite_eq_left z]; have zero : a=0 ∨ b=0 :=
          mul_eq_zero.mp (le_antisymm (mul_nonpos_of_nonpos_of_nonneg p q) z)
        rcases zero with rfl|rfl <;> simp only [max_def] <;> split_ifs <;> linarith
      · rw [ite_eq_right z,abs_of_nonpos p,abs_of_nonneg q]
        simp only [min_def,max_def]; split_ifs <;> linarith
    · rw [ite_eq_left (mul_nonneg_of_nonpos_of_nonpos p q)]
      simp only [max_def]; split_ifs <;> linarith
  have bound (u : I → ℝ) (hu : ∀ i,0 ≤ u i) side : |margin u side| ≤ ∑ i,u i := by
    unfold margin; apply (abs_sum_le_sum_abs _ _).trans; apply sum_le_sum; intro i _
    cases side i <;> simp [abs_of_nonneg (hu i)]
  refine ⟨localPrice,?_⟩; constructor
  · intro all; let f := fun i ↦ decide (w i=0)
    have a : margin w f=∑ i,w i := by
      apply sum_congr rfl; intro i _; by_cases h : w i=0 <;> simp [f,h]
    have b : margin v f= -(∑ i,v i) := by
      rw [← sum_neg_distrib]; apply sum_congr rfl; intro i _
      rcases dis i with h|h <;> simp [f,h]
    have h := all f; rw [a,b,localPrice] at h
    have u := sum_nonneg (s := univ) (fun i _ ↦ (nn i).1)
    have v' := sum_nonneg (s := univ) (fun i _ ↦ (nn i).2)
    split_ifs at h with sign
    · have eq := le_antisymm (mul_nonpos_of_nonneg_of_nonpos u (neg_nonpos.mpr v')) sign
      rcases mul_eq_zero.mp eq with z|z
      · exact (min_le_left ..).trans (z ▸ pc)
      · have eq := neg_eq_zero.mp z; exact (min_le_right ..).trans (eq ▸ pc)
    · rw [abs_of_nonneg u,abs_neg,abs_of_nonneg v'] at h
      exact sub_nonpos.mp ((le_max_right ..).trans_eq h)
  · intro cap side; rw [localPrice]; split_ifs; · rfl
    rw [max_eq_left]; apply sub_nonpos.mpr; exact (min_le_min (bound w (fun i ↦ (nn i).1) side)
      (bound v (fun i ↦ (nn i).2) side)).trans cap

end MathlibExt.Combinatorics.SplitVertexCutPenalty
