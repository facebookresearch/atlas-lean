/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptiveCausalMoments

/-!
# Root-flip identities for weighted cross triples

Weighted sums of cross-triple probabilities with a coordinate factor, after flipping the root,
expressed through conditional expectations and conditional masses.

## i. Overview

Technical identities: `baseSum` of a coordinate times a cross-triple probability with the root
flipped equals a conditional expectation times a conditional mass. Unconditional. Part of the
causal-kernel proof of the decision-tree OSSS inequality for monotonic measures
(`AdaptiveCausalKernel` → `AdaptiveCausalOSSS.adaptive_tree_osss`).

## ii. Key results

- `baseSum_coord_mul_crossTripleProb_right_rootFlip_eq_cExp_mul_condMass`: right root-flip identity.
- `baseSum_coord_mul_crossTripleProb_left_rootFlip_eq_cExp_mul_condMass`: left root-flip identity.

## iii. Table of contents

- A. Root-flip identities

## iv. References

* R. O'Donnell, M. Saks, O. Schramm, R. Servedio, *Every decision tree has an influential variable*,
  FOCS 2005.
-/

@[expose] public section

open scoped BigOperators

namespace StatMech
namespace OSSS
namespace AdaptiveCausalKernel

open Coding Monotonic

variable {E : Type*} [Fintype E] [DecidableEq E]

lemma cExp_coord_eq_condProbBit_true (mu : ConfigSpace E → ℝ)
    (F : Finset E) (seed : ConfigSpace E) (q : E) :
    Lindeberg.cExp mu F (Lindeberg.coord q) seed =
      condProbBit mu F seed q true := by
  rw [GrandCoupling.condProbBit_true_eq_open]
  unfold Lindeberg.cExp Lindeberg.coord condProbOpen OpenAt
  apply Finset.sum_congr rfl
  intro target _
  by_cases hq : target q
  · simp [hq]
  · simp [hq]

/-! ## A. Root-flip identities -/

/-- Let `q ∉ F`. Summing over configurations that agree with `Function.update seed q z` on
`insert q F`, a summand `coord q x * (W c false (x q) * G false x + W c true (x q) * G true x)`
with `c = condProbClosed mu F x q` may be evaluated with `coord q x = if z then 1 else 0`,
`x q = z` and `c = condProbClosed mu F seed q`, which are constant on that class. -/
private lemma baseSum_coord_mul_insert_update (mu : ConfigSpace E → ℝ)
    {F : Finset E} {seed : ConfigSpace E} {q : E} (hqF : q ∉ F) (z : Bool)
    (W : ℝ → Bool → Bool → ℝ) (G : Bool → ConfigSpace E → ℝ) :
    baseSum (insert q F) (Function.update seed q z) (fun x =>
        Lindeberg.coord q x *
          (W (condProbClosed mu F x q) false (x q) * G false x +
            W (condProbClosed mu F x q) true (x q) * G true x)) =
      (if z then 1 else 0) *
        (W (condProbClosed mu F seed q) false z *
            baseSum (insert q F) (Function.update seed q z) (G false) +
          W (condProbClosed mu F seed q) true z *
            baseSum (insert q F) (Function.update seed q z) (G true)) := by
  unfold baseSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hA : Agree (insert q F) (Function.update seed q z) x
  · have hbit : x q = z := by
      have h := hA q (Finset.mem_insert_self q F)
      simpa using h
    have hag : Agree F seed x := by
      intro y hy
      have hyq : y ≠ q := fun hyq => hqF (hyq ▸ hy)
      have h := hA y (Finset.mem_insert_of_mem hy)
      rw [Function.update_of_ne hyq] at h
      exact h
    simp [hA, Lindeberg.coord, hbit, condProbClosed_congr mu F x seed q hag]
  · simp [hA]

lemma baseSum_coord_mul_crossTripleProb_right_rootFlip
    (mu : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < mu ω)
    (F : Finset E) (base left seed : ConfigSpace E) {R : Finset E}
    (q : E) (hq : q ∈ R) (closed opened : TripleOrder (R.erase q))
    (hR : R = Finset.univ \ F) :
    baseSum F seed (fun right =>
        Lindeberg.coord q right *
          crossTripleProb mu F base left right
            (.node q hq .flip closed opened)) =
      condProbBit mu F seed q true *
        targetProb mu F base left
          (TripleOrder.leftOrder (.node q hq .flip closed opened)) := by
  have hqF : q ∉ F := (Finset.mem_sdiff.mp (hR ▸ hq)).2
  have hchild : R.erase q = Finset.univ \ insert q F := by
    rw [hR, Finset.sdiff_insert]
  rw [baseSum_split F seed (fun right =>
    Lindeberg.coord q right *
      crossTripleProb mu F base left right
        (.node q hq .flip closed opened)) q hqF]
  let a := condProbClosed mu F base q
  let p := condProbClosed mu F left q
  let r := condProbClosed mu F seed q
  have hbranch (z : Bool) :
      baseSum (insert q F) (Function.update seed q z) (fun right =>
          Lindeberg.coord q right *
            crossTripleProb mu F base left right
              (.node q hq .flip closed opened)) =
        (if z then 1 else 0) *
          (crossTripleWeight .flip a p r false (left q) z *
              baseSum (insert q F) (Function.update seed q z) (fun right =>
                crossTripleProb mu (insert q F)
                  (Function.update base q false) left right closed) +
            crossTripleWeight .flip a p r true (left q) z *
              baseSum (insert q F) (Function.update seed q z) (fun right =>
                crossTripleProb mu (insert q F)
                  (Function.update base q true) left right opened)) :=
    baseSum_coord_mul_insert_update mu hqF z
      (fun c b y => crossTripleWeight .flip a p c b (left q) y)
      (fun b right => crossTripleProb mu (insert q F) (Function.update base q b) left right
        (cond b opened closed))
  rw [hbranch false, hbranch true]
  simp only [Bool.false_eq_true, ite_false, zero_mul, zero_add, ite_true, one_mul]
  rw [baseSum_crossTripleProb_right_eq_targetProb mu hpos
    (insert q F) (Function.update base q false) left
    (Function.update seed q true) closed hchild]
  rw [baseSum_crossTripleProb_right_eq_targetProb mu hpos
    (insert q F) (Function.update base q true) left
    (Function.update seed q true) opened hchild]
  have hopen : bitWeight r true = condProbBit mu F seed q true := by
    have hsum := condProbBit_true_add_false mu F seed q
      (condNorm_pos hpos F seed).ne'
    unfold r condProbClosed bitWeight
    simp only [ite_true]
    linarith
  rw [TripleOrder.leftOrder, targetProb]
  simp only [crossTripleWeight, splitWeight, TripleMode.leftIndependent,
    Bool.false_eq_true, ite_false]
  rw [hopen]
  ring

lemma baseSum_coord_mul_crossTripleProb_right_rootFlip_eq_cExp_mul_condMass
    (mu : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < mu ω)
    (F : Finset E) (driver left rightSeed : ConfigSpace E) {R : Finset E}
    (q : E) (hq : q ∈ R) (closed opened : TripleOrder (R.erase q))
    (hR : R = Finset.univ \ F) :
    baseSum F rightSeed (fun right =>
        Lindeberg.coord q right *
          crossTripleProb mu F driver left right
            (.node q hq .flip closed opened)) =
      Lindeberg.cExp mu F (Lindeberg.coord q) rightSeed *
        condMass mu F left left := by
  rw [baseSum_coord_mul_crossTripleProb_right_rootFlip
    mu hpos F driver left rightSeed q hq closed opened hR]
  rw [targetProb_eq_condMass_core mu hpos F driver left]
  · rw [cExp_coord_eq_condProbBit_true]
  · exact hR

lemma baseSum_coord_mul_crossTripleProb_left_rootFlip_eq_cExp_mul_condMass
    (mu : ConfigSpace E → ℝ) (hpos : ∀ ω, 0 < mu ω)
    (F : Finset E) (driver right leftSeed : ConfigSpace E) {R : Finset E}
    (q : E) (hq : q ∈ R) (closed opened : TripleOrder (R.erase q))
    (hR : R = Finset.univ \ F) :
    baseSum F leftSeed (fun left =>
        Lindeberg.coord q left *
          crossTripleProb mu F driver left right
            (.node q hq .flip closed opened)) =
      Lindeberg.cExp mu F (Lindeberg.coord q) leftSeed *
        condMass mu F right right := by
  have hqF : q ∉ F := (Finset.mem_sdiff.mp (hR ▸ hq)).2
  have hchild : R.erase q = Finset.univ \ insert q F := by
    rw [hR, Finset.sdiff_insert]
  rw [baseSum_split F leftSeed (fun left =>
    Lindeberg.coord q left *
      crossTripleProb mu F driver left right
        (.node q hq .flip closed opened)) q hqF]
  let a := condProbClosed mu F driver q
  let p := condProbClosed mu F leftSeed q
  let r := condProbClosed mu F right q
  have hbranch (z : Bool) :
      baseSum (insert q F) (Function.update leftSeed q z) (fun left =>
          Lindeberg.coord q left *
            crossTripleProb mu F driver left right
              (.node q hq .flip closed opened)) =
        (if z then 1 else 0) *
          (crossTripleWeight .flip a p r false z (right q) *
              baseSum (insert q F) (Function.update leftSeed q z) (fun left =>
                crossTripleProb mu (insert q F)
                  (Function.update driver q false) left right closed) +
            crossTripleWeight .flip a p r true z (right q) *
              baseSum (insert q F) (Function.update leftSeed q z) (fun left =>
                crossTripleProb mu (insert q F)
                  (Function.update driver q true) left right opened)) :=
    baseSum_coord_mul_insert_update mu hqF z
      (fun c b y => crossTripleWeight .flip a c r b y (right q))
      (fun b left => crossTripleProb mu (insert q F) (Function.update driver q b) left right
        (cond b opened closed))
  rw [hbranch false, hbranch true]
  simp only [Bool.false_eq_true, ite_false, zero_mul, zero_add, ite_true, one_mul]
  rw [baseSum_crossTripleProb_left_eq_targetProb mu hpos
    (insert q F) (Function.update driver q false) right
    (Function.update leftSeed q true) closed hchild]
  rw [baseSum_crossTripleProb_left_eq_targetProb mu hpos
    (insert q F) (Function.update driver q true) right
    (Function.update leftSeed q true) opened hchild]
  rw [targetProb_eq_condMass_core mu hpos (insert q F)
    (Function.update driver q false) right closed.rightOrder hchild]
  rw [targetProb_eq_condMass_core mu hpos (insert q F)
    (Function.update driver q true) right opened.rightOrder hchild]
  have hopen : bitWeight p true = condProbBit mu F leftSeed q true := by
    have hsum := condProbBit_true_add_false mu F leftSeed q
      (condNorm_pos hpos F leftSeed).ne'
    unfold p condProbClosed bitWeight
    simp only [ite_true]
    linarith
  have hchain := condMass_chain_step mu hpos F right q hqF
  rw [condProbBit_eq_closed_or_one_sub mu hpos F right q] at hchain
  rw [cExp_coord_eq_condProbBit_true, ← hopen]
  simp only [crossTripleWeight]
  rw [show
      overlapWeight a p false true * bitWeight r (right q) *
            condMass mu (insert q F) right right +
          overlapWeight a p true true * bitWeight r (right q) *
            condMass mu (insert q F) right right =
        (overlapWeight a p false true + overlapWeight a p true true) *
          bitWeight r (right q) * condMass mu (insert q F) right right by ring]
  rw [overlapWeight_sum_base]
  simp only [ite_true]
  rw [show 1 - p = bitWeight p true by simp [bitWeight]]
  rw [hchain]
  unfold r
  cases right q <;> simp [bitWeight] <;> ring

end AdaptiveCausalKernel
end OSSS
end StatMech
