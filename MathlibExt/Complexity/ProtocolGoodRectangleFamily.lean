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
/-- **A disjoint family of reliable rectangles.** On finite input sets, a randomized two-party
protocol with communication cost $c$ and error at most $\varepsilon\ge0$ under a joint input law
predicts a Boolean output. For every $L>0$ there are at most $2^c$ pairwise disjoint rectangles
(products of row and column subsets) whose union has probability at least $1-1/L$. Each has a
constant prediction: the probability of landing there and predicting incorrectly is at most
$L\varepsilon$ times the probability of landing there. The cost is the worst-case bit count.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 3, Theorem 3.8, p. 50. -/
theorem protocol_good_rectangle_family {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : StdSimplex ℝ (X × Y)) (P : RandomizedProtocol X Y) (f : X → Y → Bool)
    {ε L : ℝ} (hε : 0 ≤ ε) (lp : 0 < L)
    (err : P.weights.sum (fun p w => w * distError μ p f) ≤ ε) :
    ∃ (G : Finset (List Bool)) (A : List Bool → Set X) (B : List Bool → Set Y)
        (out : List Bool → Bool),
      let mem := fun t (z : X × Y) => z.1 ∈ A t ∧ z.2 ∈ B t
      G.card ≤ 2^P.cost ∧ (∀ s ∈ G, ∀ t ∈ G, ∀ z, mem s z → mem t z → s = t) ∧
      (1-1/L ≤ ∑ z : X × Y, if ∃ t ∈ G, mem t z then μ.weights z else 0) ∧
      ∀ t ∈ G, (∑ z : X × Y, if mem t z ∧ f z.1 z.2 ≠ out t then μ.weights z else 0) ≤
        L*ε*(∑ z : X × Y, if mem t z then μ.weights z else 0) := by
  classical
  obtain ⟨p,hp,minimal⟩ := P.weights.support.exists_min_image (distError μ · f)
    P.support_weights_nonempty
  have hc : p.depth ≤ P.cost := le_sup hp
  have he : distError μ p f ≤ ε := by
    calc _ = ∑ q ∈ P.weights.support, P.weights q * distError μ p f := by
           rw [← sum_mul,show ∑ q ∈ P.weights.support, P.weights q = 1 from P.total,one_mul]
         _ ≤ _ := (sum_le_sum (fun q hq => mul_le_mul_of_nonneg_left (minimal q hq)
           (P.weights_nonneg q))).trans err
  let τ (z : X × Y) := p.transcript z.1 z.2
  let mass t := ∑ z ∈ univ.filter (τ · = t), μ.weights z
  let loss t := ∑ z ∈ univ.filter (τ · = t), μ.weights z * errorIndicator p f z.1 z.2
  have mass_nn t : 0 ≤ mass t := sum_nonneg fun _ _ => μ.weights_nonneg _
  have nn t : 0 ≤ loss t := sum_nonneg fun z _ => mul_nonneg (μ.weights_nonneg _) (by
    simp only [errorIndicator]; split <;> norm_num)
  let good := p.leaves.filter fun t => loss t ≤ L*ε*mass t
  let bad := p.leaves \ good
  have partition (t) (ht : t ∈ bad) : L*ε*mass t ≤ loss t := by
    have n := (mem_sdiff.mp ht).2
    exact le_of_not_ge (fun le => n (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,le⟩))
  have sumloss : (∑ t ∈ p.leaves, loss t) ≤ ε :=
    (sum_fiberwise_of_maps_to (fun z _ => p.transcript_mem_leaves z.1 z.2) _).le.trans he
  have badmass : (∑ t ∈ bad, mass t) ≤ 1/L := by
    by_cases z : ε = 0
    · have clean (t) (ht : t ∈ p.leaves) : loss t = 0 := by
        apply le_antisymm _ (nn t); exact (single_le_sum (fun u _ => nn u) ht).trans (z ▸ sumloss)
      have none : bad = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht =>
        (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,by
          rw [clean t (mem_sdiff.mp ht).1,z]; simp⟩)
      rw [none,sum_empty]; positivity
    · have charged : (L*ε)*(∑ t ∈ bad, mass t) ≤ ε := by
        rw [mul_sum]; exact (sum_le_sum partition).trans
          ((sum_le_sum_of_subset_of_nonneg sdiff_subset (fun t _ _ => nn t)).trans sumloss)
      apply (le_div_iff₀ lp).mpr; nlinarith only [charged,lt_of_le_of_ne hε (Ne.symm z)]
  have splitMass : (∑ t ∈ bad, mass t) + ∑ t ∈ good, mass t = 1 :=
    ((sum_sdiff (filter_subset ..)).trans (sum_fiberwise_of_maps_to
      (fun z _ => p.transcript_mem_leaves z.1 z.2) _)).trans μ.total_of_fintype
  let A := fun t => {x | ∃ y, p.transcript x y = t}
  let B := fun t => {y | ∃ x, p.transcript x y = t}
  have output (t) : ∃ b, ∀ z : X × Y, τ z = t → p.eval z.1 z.2 = b := by
    by_cases e : ∃ z, τ z = t
    · obtain ⟨z,hz⟩ := e; exact ⟨_,fun u hu => p.eval_eq_of_transcript_eq (hu.trans hz.symm)⟩
    · exact ⟨false,fun z hz => (e ⟨z,hz⟩).elim⟩
  choose b hb using output
  refine ⟨good,A,B,b,?_,?_,?_,?_⟩
  · exact (card_le_card (filter_subset ..)).trans
      (p.card_leaves_le.trans (Nat.pow_le_pow_right (by decide) hc))
  · intro s _ t _ z hs ht
    exact ((p.transcript_eq_iff ..).mpr hs).symm.trans ((p.transcript_eq_iff ..).mpr ht)
  · have sumgood : ∑ t ∈ good, mass t = ∑ z : X × Y, if τ z ∈ good then μ.weights z else 0 := by
      simp only [mass,sum_filter]; rw [sum_comm]; simp
    have eq z : (∃ t ∈ good, z.1 ∈ A t ∧ z.2 ∈ B t) ↔ τ z ∈ good := by
      simp only [A,B,Set.mem_ofPred_eq, ← p.transcript_eq_iff]; simp [τ]
    simp only [eq, ← sumgood]; linarith
  · intro t ht
    simp only [A,B,Set.mem_ofPred_eq, ← p.transcript_eq_iff]
    have e : (∑ z : X × Y, if τ z = t ∧ f z.1 z.2 ≠ b t then μ.weights z else 0) = loss t := by
      rw [show loss t = _ from sum_filter ..]; apply sum_congr rfl; intro z _
      by_cases h : τ z = t <;> simp [h,errorIndicator,hb t z,eq_comm]
    change (∑ z : X × Y, if τ z = t ∧ f z.1 z.2 ≠ b t then μ.weights z else 0) ≤ _
    rw [e]
    exact (mem_filter.mp ht).2.trans_eq (by rw [show mass t = _ from sum_filter ..])

end MathlibExt.Computability.CommunicationComplexity
