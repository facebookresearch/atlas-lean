/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.ReciprocalScaling.Topology
import Mathlib.Tactic

/-!
# The punctured part of the reciprocal quotient
-/

public noncomputable section
open Set Function Topology
namespace Topology.ReciprocalScaling
open scoped Topology.ReciprocalScaling

private lemma range_h : range horizontal = (fun p : ℝ × ℝ => label p.1 p.2) '' {p | p.1 ≠ 0} := by
  ext q; constructor
  · rintro ⟨u,rfl⟩; exact ⟨(1,u),one_ne_zero,rfl⟩
  · rintro ⟨⟨x,y⟩,h,rfl⟩; exact ⟨x*y,(to_horizontal y h).symm⟩

private lemma range_v : range vertical = (fun p : ℝ × ℝ => label p.1 p.2) '' {p | p.2 ≠ 0} := by
  ext q; constructor
  · rintro ⟨u,rfl⟩; exact ⟨(u,1),one_ne_zero,rfl⟩
  · rintro ⟨⟨x,y⟩,h,rfl⟩; exact ⟨x*y,(to_vertical x h).symm⟩

lemma project_open : IsOpenQuotientMap (fun p : ℝ × ℝ => label p.1 p.2) :=
  MulAction.isOpenQuotientMap_quotientMk

lemma horizontal_open : IsOpenEmbedding horizontal :=
  ⟨Function.LeftInverse.isEmbedding horizontal_read product_continuous continuous_horizontal,
    range_h ▸ project_open.isOpenMap _ (isOpen_ne_fun continuous_fst continuous_const)⟩

lemma vertical_open : IsOpenEmbedding vertical :=
  ⟨Function.LeftInverse.isEmbedding vertical_read product_continuous continuous_vertical,
    range_v ▸ project_open.isOpenMap _ (isOpen_ne_fun continuous_snd continuous_const)⟩

lemma cover : range horizontal ∪ range vertical = {tip}ᶜ := by
  ext q; constructor
  · rintro (⟨x,rfl⟩|⟨x,rfl⟩); exacts [horizontal_tip x,vertical_tip x]
  · intro n; rcases labels_exhaust q with h|h|h
    exacts [Or.inl ⟨_,h.symm⟩,Or.inr ⟨_,h.symm⟩,False.elim (n h)]

lemma tip_closed : IsClosed ({tip} : Set Orbit) := by
  rw [← isOpen_compl_iff,← cover]
  exact horizontal_open.isOpen_range.union vertical_open.isOpen_range

/-- **Orbit space without the origin orbit.** The subspace of orbits other than `tip`. -/
abbrev Punctured := {q : Orbit // q ≠ tip}

/-- **Left sheet.** The horizontal chart `horizontal u` as a point of `Punctured`. -/
@[expose]
def left (u : ℝ) : Punctured := ⟨horizontal u,horizontal_tip u⟩
/-- **Right sheet.** The vertical chart `vertical u` as a point of `Punctured`. -/
@[expose]
def right (u : ℝ) : Punctured := ⟨vertical u,vertical_tip u⟩

lemma left_open : IsOpenEmbedding left := by
  have emb := tip_closed.isOpen_compl.isOpenEmbedding_subtypeVal
  exact (emb.of_comp_iff left).mp horizontal_open
lemma right_open : IsOpenEmbedding right := by
  have emb := tip_closed.isOpen_compl.isOpenEmbedding_subtypeVal
  exact (emb.of_comp_iff right).mp vertical_open

/-- **Two sheets glued.** The map from two copies of the real line given by `left` on the first
copy and `right` on the second. -/
@[expose]
def glue : ℝ ⊕ ℝ → Punctured := Sum.elim left right

/-- **Removing the fixed orbit leaves the real line with two origins.**
The two real charts of the reciprocal scaling quotient cover the complement of the origin orbit.
Their disjoint union maps openly and quotiently onto that complement, identifying opposite
sheets at the same nonzero product and nowhere else. Each sheet is openly embedded.

Source: Derived here in connection with the line action posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.5x, printed p. 158.
-/
theorem doubled_line : IsOpenQuotientMap glue ∧ IsOpenEmbedding left ∧ IsOpenEmbedding right ∧
    ∀ s t, left s = right t ↔ s = t ∧ s ≠ 0 := by
  refine ⟨⟨?_,left_open.continuous.sumElim right_open.continuous,?_⟩,left_open,right_open,?_⟩
  · intro q; rcases labels_exhaust q.val with e|e|e
    exacts [⟨Sum.inl _,Subtype.ext e.symm⟩,⟨Sum.inr _,Subtype.ext e.symm⟩,False.elim (q.property e)]
  · exact left_open.isOpenMap.sumElim right_open.isOpenMap
  · intro s t; exact Subtype.ext_iff.trans (across s t)

end Topology.ReciprocalScaling
