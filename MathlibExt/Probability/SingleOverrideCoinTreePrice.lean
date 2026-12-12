/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# One paid override in a random-bit decision tree

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.1, random bits, pp. 17–18; §3.4, bit-by-bit conditional values, pp. 59–60. Vadhan follows
conditional values while fixing random bits. The post-observation single-use override, optimal
policy and exact break-even fee are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.SingleOverrideCoinTreePrice

/-- **Fair computation with real leaf rewards.** At an internal node a fresh fair bit
chooses its left or right continuation; leaves need not all have the same depth.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.1, random bits, pp. 17–18; §3.4, bit-by-bit conditional values, pp. 59–60. Vadhan describes
conditional values along prefixes of fair random bits. This tree allows real terminal payoffs. -/
inductive Tree where
  | leaf (x : ℝ)
  | fork (l r : Tree)

/-- **Ordinary value with no override.** A fresh fair bit averages the continuations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.1, random bits, pp. 17–18; §3.4, bit-by-bit conditional values, pp. 59–60. Vadhan uses
conditional success probabilities on a coin tree. This version averages arbitrary real payoffs.
-/
noncomputable def mean : Tree → ℝ
  | .leaf x => x
  | .fork l r => (mean l+mean r)/2

/-- **Attainable policy rewards with one override available.** After observing the
bit, either keep that branch and its unused override or pay the fee and enter the opposite
branch without another override. Decisions on the two possible observed bits may differ.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.1, random bits, pp. 17–18; §3.4, bit-by-bit conditional values, pp. 59–60. Vadhan makes
choices at bit prefixes. This protocol gives one post-observation replacement and charges for
using it. -/
def Can (fee : ℝ) : Tree → ℝ → Prop
  | .leaf x, y => y = x
  | .fork l r, y => ∃ a b, (Can fee l a ∨ a = mean r - fee) ∧
      (Can fee r b ∨ b = mean l - fee) ∧ y = (a+b)/2

/-- **Best continuation value with one paid override.** The unspent option may be
retained separately in each observed branch; spending it replaces that continuation by the
ordinary value of the opposite child less the fee.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.1, random bits, pp. 17–18; §3.4, bit-by-bit conditional values, pp. 59–60. Vadhan evaluates
random-bit prefixes. This recurrence is for the paid replacement option, not ordinary greedy bit
fixing. -/
noncomputable def opt (fee : ℝ) : Tree → ℝ
  | .leaf x => x
  | .fork l r => (max (opt fee l) (mean r-fee)+max (opt fee r) (mean l-fee))/2

/-- **Largest sibling gap.** Take the largest absolute difference of ordinary child
means anywhere in the tree, with zero at a leaf.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.1, random bits, pp. 17–18; §3.4, bit-by-bit conditional values, pp. 59–60. Vadhan compares
the two conditional continuations. This quantity collects their gaps over all prefixes. -/
noncomputable def gap : Tree → ℝ
  | .leaf _ => 0
  | .fork l r => max |mean l-mean r| (max (gap l) (gap r))

/-- **Attainable optimum and global break-even fee.** The optimal expected value
compares retaining the option in the observed child with cashing it in for the other child's
ordinary mean minus the fee. For a nonnegative fee the option adds nothing at the root
exactly when every sibling gap in ordinary mean is at most the fee. This includes gaps in
subtrees that are not chosen by a root-level greedy comparison.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.1, random bits, pp. 17–18; §3.4, bit-by-bit conditional values, pp. 59–60. Vadhan follows
prefix values in conditional-expectation derandomization. The single-use option and its sharp
pricing test are proved here. -/
theorem price (fee : ℝ) (nonneg : 0 ≤ fee) (t : Tree) :
    IsGreatest {x | Can fee t x} (opt fee t) ∧ mean t≤opt fee t ∧
      (opt fee t=mean t ↔ gap t≤fee) := by
  induction t with
  | leaf x =>
    refine ⟨⟨rfl,?_⟩,le_rfl,by simp [opt,gap,mean,nonneg]⟩
    intro y h; exact le_of_eq h
  | fork l r il ir =>
    have left : Can fee l (max (opt fee l) (mean r-fee)) ∨
        max (opt fee l) (mean r-fee)=mean r-fee := by
      rcases le_total (opt fee l) (mean r-fee) with a|a
      · exact Or.inr (max_eq_right a)
      · exact Or.inl ((max_eq_left a).symm ▸ il.1.1)
    have right : Can fee r (max (opt fee r) (mean l-fee)) ∨
        max (opt fee r) (mean l-fee)=mean l-fee := by
      rcases le_total (opt fee r) (mean l-fee) with a|a
      · exact Or.inr (max_eq_right a)
      · exact Or.inl ((max_eq_left a).symm ▸ ir.1.1)
    have ol := le_max_left (opt fee l) (mean r-fee)
    have orr := le_max_left (opt fee r) (mean l-fee)
    have a := le_max_right (opt fee l) (mean r-fee); have b := le_max_right (opt fee r) (mean l-fee)
    change IsGreatest _ ((max (opt fee l) (mean r-fee)+max (opt fee r) (mean l-fee))/2) ∧ _
    refine ⟨⟨⟨_,_,left,right,rfl⟩,?_⟩,?_,?_⟩
    · rintro y ⟨u,v,hl,hr,rfl⟩
      have ub := hl.elim (fun m ↦ (il.1.2 m).trans ol) (fun eq ↦ eq ▸ a)
      have vb := hr.elim (fun m ↦ (ir.1.2 m).trans orr) (fun eq ↦ eq ▸ b)
      linarith
    · change (mean l+mean r)/2≤(max (opt fee l) (mean r-fee)+max (opt fee r) (mean l-fee))/2
      linarith [il.2.1,ir.2.1]
    · change (max (opt fee l) (mean r-fee)+max (opt fee r) (mean l-fee))/2=(mean l+mean r)/2 ↔ _
      change _ ↔ max |mean l-mean r| (max (gap l) (gap r))≤fee; rw [max_le_iff,max_le_iff,abs_le]
      constructor
      · intro eq; refine ⟨⟨by linarith [il.2.1,ir.2.1],by linarith [il.2.1,ir.2.1]⟩,
          (il.2.2.mp (by linarith [il.2.1,ir.2.1])),(ir.2.2.mp (by linarith [il.2.1,ir.2.1]))⟩
      · rintro ⟨⟨lo,hi⟩,gl,gr⟩; rw [il.2.2.mpr gl,ir.2.2.mpr gr,max_eq_left (by linarith),
          max_eq_left (by linarith)]

end MathlibExt.Probability.SingleOverrideCoinTreePrice
