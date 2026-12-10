/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Minimax
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Convexity

open scoped Classical in
/-- **A large nearly monochromatic rectangle.** Suppose a randomized protocol of cost $c$
errs with probability at most $\varepsilon$ under a finite joint input law. For every $L>1$
some rectangle has mass at least $(1-1/L)/2^c$ and a constant answer whose error mass there
is at most $L\varepsilon$ times the rectangle mass. No independence of the inputs is needed.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 3, Theorem 3.8 and Corollary 3.9, p. 50. -/
theorem exists_large_biased_rectangle {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : StdSimplex ℝ (X × Y)) (P : RandomizedProtocol X Y) (f : X → Y → Bool)
    {ε L : ℝ} (hε : 0 ≤ ε) (hL : 1 < L)
    (err : P.weights.sum (fun p w => w * distError μ p f) ≤ ε) :
    ∃ (A : Set X) (B : Set Y) (b : Bool),
      let m := ∑ z : X × Y, if z.1 ∈ A ∧ z.2 ∈ B then μ.weights z else 0
      (1 - 1 / L) / 2 ^ P.cost ≤ m ∧
        (∑ z : X × Y, if (z.1 ∈ A ∧ z.2 ∈ B) ∧ f z.1 z.2 ≠ b then μ.weights z else 0) ≤
          L * ε * m := by
  classical
  obtain ⟨p,hc,he⟩ : ∃ p : Protocol X Y, p.depth ≤ P.cost ∧ distError μ p f ≤ ε := by
    by_contra! no
    have lt := sum_lt_sum_of_nonempty P.support_weights_nonempty fun p hp =>
      mul_lt_mul_of_pos_left (no p (show p.depth ≤ P.cost from le_sup hp))
        ((P.weights_nonneg p).lt_of_ne (Finsupp.mem_support_iff.mp hp).symm)
    have tot : ∑ p ∈ P.weights.support, P.weights p = 1 := P.total
    rw [← sum_mul,tot,one_mul] at lt; exact err.not_gt lt
  let τ (z : X × Y) := p.transcript z.1 z.2
  let mass (t) := ∑ z ∈ univ.filter (τ · = t), μ.weights z
  let loss (t) := ∑ z ∈ univ.filter (τ · = t), μ.weights z * errorIndicator p f z.1 z.2
  have nn t : 0 ≤ loss t := sum_nonneg fun z _ => mul_nonneg (μ.weights_nonneg _) (by
    unfold errorIndicator; split <;> norm_num)
  have allmass : ∑ t ∈ p.leaves, mass t = 1 :=
    (sum_fiberwise_of_maps_to (fun z _ => p.transcript_mem_leaves z.1 z.2) _).trans
      μ.total_of_fintype
  have allloss : ∑ t ∈ p.leaves, loss t ≤ ε :=
    (sum_fiberwise_of_maps_to (fun z _ => p.transcript_mem_leaves z.1 z.2) _).le.trans he
  let good := p.leaves.filter fun t => loss t ≤ L * ε * mass t
  let bad := p.leaves \ good
  have splitMass : ∑ t ∈ bad, mass t + ∑ t ∈ good, mass t = 1 :=
    (sum_sdiff (filter_subset ..)).trans allmass
  have badsum : ∑ t ∈ bad, loss t ≤ ε :=
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun t _ _ => nn t)).trans allloss
  have lp : 0 < L := by linarith
  have small : ∑ t ∈ bad, mass t ≤ 1 / L := by
    rcases bad.eq_empty_or_nonempty with H | H
    · simp [H,lp.le]
    · have lt := sum_lt_sum_of_nonempty H (fun t (ht : t ∈ bad) =>
        lt_of_not_ge (fun q => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,q⟩)))
      change (∑ t ∈ bad, L * ε * mass t) < ∑ t ∈ bad, loss t at lt
      rw [← mul_sum] at lt
      have epos : 0 < ε := lt_of_le_of_ne hε (by rintro rfl; simp at lt; linarith)
      apply (le_div_iff₀ lp).2; nlinarith only [lt.trans_le badsum,epos]
  have target : 0 < 1 - 1 / L := by apply sub_pos.mpr; rw [div_lt_one lp]; exact hL
  have heavy : 1 - 1 / L ≤ ∑ t ∈ good, mass t := by linarith
  obtain ⟨t,ht,hmax⟩ := good.exists_max_image mass (by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty,sum_empty] at heavy
    exact target.not_ge heavy)
  have hc' : (good.card : ℝ) ≤ 2 ^ P.cost := by
    exact_mod_cast ((card_le_card (filter_subset ..)).trans
      (p.card_leaves_le.trans (Nat.pow_le_pow_right (by decide) hc)))
  have wm : 0 ≤ mass t := sum_nonneg fun _ _ => μ.weights_nonneg _
  have low : (1 - 1 / L) / 2 ^ P.cost ≤ mass t := by
    apply (div_le_iff₀ (by positivity)).2
    calc _ ≤ ∑ u ∈ good, mass u := heavy
         _ ≤ ∑ _u ∈ good, mass t := sum_le_sum hmax
         _ ≤ _ := by simp; nlinarith only [mul_le_mul_of_nonneg_right hc' wm]
  obtain ⟨b,hb⟩ : ∃ b, ∀ z : X × Y, τ z = t → p.eval z.1 z.2 = b := by
    by_cases yes : ∃ z, τ z = t
    · obtain ⟨z,hz⟩ := yes; exact ⟨_, fun w hw => p.eval_eq_of_transcript_eq (hw.trans hz.symm)⟩
    · exact ⟨false,fun z hz => (yes ⟨z,hz⟩).elim⟩
  refine ⟨{x | ∃ y, p.transcript x y = t}, {y | ∃ x, p.transcript x y = t}, b, ?_⟩
  simp only [Set.mem_ofPred_eq, ← p.transcript_eq_iff]
  change _ ≤ (∑ z, if τ z = t then μ.weights z else 0) ∧ _
  have e : (∑ z : X × Y, if τ z = t ∧ f z.1 z.2 ≠ b then μ.weights z else 0) = loss t := by
    rw [show loss t = _ from sum_filter ..]; apply sum_congr rfl
    intro z _; by_cases h : τ z = t <;> simp [h,errorIndicator,hb,eq_comm]
  have me : (∑ z : X × Y, if τ z = t then μ.weights z else 0) = mass t := (sum_filter ..).symm
  change _ ≤ _ ∧ (∑ z, if τ z = t ∧ f z.1 z.2 ≠ b then μ.weights z else 0) ≤ L * ε * _
  rw [e,me]
  exact ⟨low,(mem_filter.mp ht).2⟩

end MathlibExt.Computability.CommunicationComplexity
