/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Odd-cycle cut losses under edge deletion

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31. Vadhan defines the unweighted cut objective. The weighted cycle
measurements and inverse classification are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OddCycleCutDeletionLosses
open Finset

/-- **Weighted cut scores on a cycle, optionally ignoring an edge.** In one tour the
vertex side changes exactly on the crossing edges. The allowed edge masks are precisely
the even-cardinality subsets: starting from either side and switching on those edges
returns to that side. For a deleted edge the same cyclic vertex assignments are used
but its crossing contributes nothing.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31. Vadhan defines graph cuts. The weighted cyclic edge-mask score
with a named deletion is defined here. -/
def scores {I : Type*} [DecidableEq I] (w : I → ℝ) (skip : Finset I) : Set ℝ :=
  {v | ∃ S : Finset I, Even S.card ∧ v=∑ i∈S \ skip,w i}

/-- **Odd-cycle cut deletion losses recover all weights up to a common level.** In
a cycle of odd size at least three take two nonnegative edge weightings and a specified
lightest edge for each. The intact optimum omits a minimum-weight edge. Removing a
named edge reduces that optimum by its own weight less the minimum weight. Hence equal
losses determine the weight vector up to one shift on every edge; adding the intact
optimum fixes that shift. Equal lightest weights and zero weights are permitted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, p. 31. Vadhan states the unweighted maximum-cut problem. The odd-cycle
deletion observations and recovery assertions are proved here. -/
theorem recover {I : Type*} [Fintype I] [DecidableEq I] (w v : I → ℝ)
    (n : ℕ) (sz : Fintype.card I = 2 * n + 1) (nontriv : 0 < n)
    (nn : ∀ i, 0 ≤ w i) (i₀ j₀ : I) (mi : ∀ i, w i₀ ≤ w i) (mj : ∀ i, v j₀ ≤ v i) :
    let best := fun (f : I → ℝ) k ↦ (∑ i,f i)-f k
    let loss := fun (f : I → ℝ) k i ↦ best f k-best f i
    IsGreatest (scores w ∅) (best w i₀) ∧
      (∀ i,IsGreatest (scores w {i}) (best w i)) ∧
      ((∀ i,loss w i₀ i=loss v j₀ i) ↔ ∃ d : ℝ,∀ i,v i=w i+d) ∧
      ((∀ i,loss w i₀ i=loss v j₀ i) → best w i₀=best v j₀ → w=v) := by
  intro best loss
  have ev i : Even ((univ : Finset I).erase i).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,sz]; exact ⟨n,by omega⟩
  have weight i : (∑ j ∈ (univ : Finset I).erase i,w j)=best w i := by
    have h := sum_erase_add (univ : Finset I) w (mem_univ i); dsimp only [best]; linarith
  have losses : (∀ i,loss w i₀ i=loss v j₀ i) ↔ ∃ d : ℝ,∀ i,v i=w i+d := by
    dsimp only [loss,best]; constructor
    · intro h; exact ⟨v j₀-w i₀,fun i ↦ by linarith only [h i]⟩
    · rintro ⟨d,h⟩ i; have minEq : v j₀=w i₀+d := by linarith only [h j₀,h i₀,mi j₀,mj i₀]
      linarith only [h i,minEq]
  refine ⟨⟨?_,?_⟩,?_,losses,?_⟩
  · exact ⟨univ.erase i₀,ev _,by simp [weight]⟩
  · rintro x ⟨S,⟨k,hk⟩,rfl⟩
    have lt : S.card<(univ : Finset I).card := by
      have le := card_le_card (subset_univ S); rw [card_univ,sz] at le ⊢; omega
    obtain ⟨j,_,absent⟩ := exists_mem_notMem_of_card_lt_card lt
    have sub := (subset_erase.mpr ⟨subset_univ S,absent⟩ : S⊆univ.erase j)
    simp only [sdiff_empty]; apply (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ ↦ nn i)).trans
    rw [weight]; dsimp only [best]; linarith only [mi j]
  · intro j; constructor
    · refine ⟨univ.erase j,ev _,?_⟩; simpa [sdiff_singleton_eq_erase] using (weight j).symm
    · rintro x ⟨S,_,rfl⟩; rw [← weight,sdiff_singleton_eq_erase]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ (subset_univ S)) (fun i _ _ ↦ nn i)
  · intro eq total; obtain ⟨d,h⟩ := losses.mp eq
    have minEq : v j₀=w i₀+d := by linarith only [h j₀,h i₀,mi j₀,mj i₀]
    dsimp only [best] at total; rw [show (∑ i,v i)=(∑ i,w i)+(Fintype.card I:ℝ)*d by
      simp [h,sum_add_distrib],minEq,sz] at total
    have nz : (2*(n:ℝ)) ≠ 0 := by positivity
    have z : d=0 := by apply mul_left_cancel₀ nz; push_cast at total; linear_combination -total
    funext i; simpa only [z,add_zero] using (h i).symm

end MathlibExt.Combinatorics.OddCycleCutDeletionLosses
