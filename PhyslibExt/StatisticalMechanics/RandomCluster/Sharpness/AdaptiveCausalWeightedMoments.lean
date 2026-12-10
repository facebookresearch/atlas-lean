/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.RandomCluster.Sharpness.AdaptiveCausalRootFlip

/-!
# Coordinate-weighted marginals of flipped cross triples

Marginals of flipped cross-triple probabilities weighted by a coordinate, and their structured
orientations.

## i. Overview

Coordinate-weighted analogues of the marginal identities of `AdaptiveCausalMoments`, used to
evaluate the cross-flip moment. Unconditional. Part of the causal-kernel proof of the decision-tree
OSSS inequality for monotonic measures (`AdaptiveCausalKernel` →
`AdaptiveCausalOSSS.adaptive_tree_osss`).

## ii. Key results

- `sum_coord_mul_flipCrossTripleProb_right_extendDecisionTreeTriple`: weighted right marginal.
- `flipCrossTripleProb_structured_orientations`: orientation identity.

## iii. Table of contents

- A. Weighted marginals

## iv. References

* R. O'Donnell, M. Saks, O. Schramm, R. Servedio, *Every decision tree has an influential variable*,
  FOCS 2005.
-/

@[expose] public section

open scoped BigOperators

namespace StatMech.OSSS.AdaptiveCausalKernel

open Coding Monotonic

variable {E : Type*} [Fintype E] [DecidableEq E]

/-! ## A. Weighted marginals -/

/-- Coordinate-weighted marginal of a flipped cross triple over one of its two samples, for
positive `mu` and `R = univ \ F`: summing `coord z x` times the flipped cross-triple probability
of the extended tree over the samples `x` agreeing with `seed` on `F`, where `x` fills the right
slot and `other` the left one when `s = true` (and the other way round when `s = false`), gives
the conditional mean of `coord z` given `seed` times the conditional mass of `other` times the
flipped base probability. -/
private lemma flipCrossTripleProb_coord_marginal_extendDecisionTreeTriple
    (mu : ConfigSpace E → ℝ) (hpos : ∀ omega, 0 < mu omega)
    (F : Finset E) (driver seed other : ConfigSpace E) (z : E) (s : Bool)
    (t : ℕ) (T : DecisionTree E) (known : ConfigSpace E) (R : Finset E)
    (hR : R = Finset.univ \ F) :
    baseSum F seed (fun x => Lindeberg.coord z x *
      flipCrossTripleProb mu F driver (if s then other else x) (if s then x else other) z
        (extendDecisionTreeTriple (some t) T known R)) =
      Lindeberg.cExp mu F (Lindeberg.coord z) seed *
        condMass mu F other other *
          flipBaseProb mu F driver z
            (extendDecisionTreeTriple (some t) T known R) := by
  induction T generalizing t F driver seed known R with
  | leaf b => simp [extendDecisionTreeTriple, baseSum]
  | node q opened closed iho ihc =>
      rw [extendDecisionTreeTriple]
      by_cases hqR : q ∈ R
      · rw [dite_eq_left hqR]
        have hqF : q ∉ F := by
          intro hqF
          have : q ∈ Finset.univ \ F := by rw [← hR]; exact hqR
          exact (Finset.mem_sdiff.mp this).2 hqF
        have hchild : R.erase q = Finset.univ \ insert q F := by
          rw [hR]
          ext x
          simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ,
            true_and, Finset.mem_insert]
          tauto
        cases t with
        | zero =>
            by_cases hzq : z = q
            · subst z
              simp only [flipCrossTripleProb, ite_true, flipBaseProb]
              cases s
              · simpa using
                  baseSum_coord_mul_crossTripleProb_left_rootFlip_eq_cExp_mul_condMass
                    mu hpos F driver other seed q hqR
                  (extendDecisionTreeTriple none closed
                    (Function.update known q false) (R.erase q))
                  (extendDecisionTreeTriple none opened
                    (Function.update known q true) (R.erase q)) hR
              · simpa using
                  baseSum_coord_mul_crossTripleProb_right_rootFlip_eq_cExp_mul_condMass
                    mu hpos F driver other seed q hqR
                  (extendDecisionTreeTriple none closed
                    (Function.update known q false) (R.erase q))
                  (extendDecisionTreeTriple none opened
                    (Function.update known q true) (R.erase q)) hR
            · simp [flipCrossTripleProb, flipBaseProb, hzq, baseSum]
        | succ t =>
            by_cases hzq : z = q
            · simp [flipCrossTripleProb, flipBaseProb, hzq, baseSum]
            · rw [baseSum_split F seed (fun x =>
                Lindeberg.coord z x *
                  flipCrossTripleProb mu F driver (if s then other else x)
                    (if s then x else other) z
                    (.node q hqR .before
                      (extendDecisionTreeTriple (some t) closed
                        (Function.update known q false) (R.erase q))
                      (extendDecisionTreeTriple (some t) opened
                        (Function.update known q true) (R.erase q)))) q hqF]
              have hbranch (b : Bool) :
                  baseSum (insert q F) (Function.update seed q b)
                    (fun x => Lindeberg.coord z x *
                      flipCrossTripleProb mu F driver (if s then other else x)
                        (if s then x else other) z
                        (.node q hqR .before
                          (extendDecisionTreeTriple (some t) closed
                            (Function.update known q false) (R.erase q))
                          (extendDecisionTreeTriple (some t) opened
                            (Function.update known q true) (R.erase q)))) =
                    bitWeight (condProbClosed mu F seed q) b *
                      (bitWeight (condProbClosed mu F driver q) false *
                        bitWeight (condProbClosed mu F other q) (other q) *
                        baseSum (insert q F) (Function.update seed q b)
                          (fun x => Lindeberg.coord z x *
                            flipCrossTripleProb mu (insert q F)
                              (Function.update driver q false) (if s then other else x)
                              (if s then x else other) z
                              (extendDecisionTreeTriple (some t) closed
                                (Function.update known q false) (R.erase q))) +
                       bitWeight (condProbClosed mu F driver q) true *
                        bitWeight (condProbClosed mu F other q) (other q) *
                        baseSum (insert q F) (Function.update seed q b)
                          (fun x => Lindeberg.coord z x *
                            flipCrossTripleProb mu (insert q F)
                              (Function.update driver q true) (if s then other else x)
                              (if s then x else other) z
                              (extendDecisionTreeTriple (some t) opened
                                (Function.update known q true) (R.erase q)))) := by
                unfold baseSum
                rw [mul_add]
                simp_rw [Finset.mul_sum]
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl
                intro x _
                by_cases hA : Agree (insert q F) (Function.update seed q b) x
                · have hbit : x q = b := by
                    have h := hA q (Finset.mem_insert_self q F)
                    simpa using h
                  have hag : Agree F seed x := by
                    intro y hy
                    have hyq : y ≠ q := fun hyq => hqF (hyq ▸ hy)
                    have h := hA y (Finset.mem_insert_of_mem hy)
                    rw [Function.update_of_ne hyq] at h
                    exact h
                  have hx : condProbClosed mu F x q =
                      condProbClosed mu F seed q :=
                    condProbClosed_congr mu F x seed q
                      (fun y hy => hag y hy)
                  simp only [hA, ite_true]
                  cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
                    rw [flipCrossTripleProb, hx, hbit] <;>
                    simp [crossTripleWeight, hzq, mul_add, mul_assoc] <;>
                    ring
                · simp [hA]
              rw [hbranch false, hbranch true]
              rw [ihc (insert q F) (Function.update driver q false)
                (Function.update seed q false) t (Function.update known q false)
                (R.erase q) hchild]
              rw [iho (insert q F) (Function.update driver q true)
                (Function.update seed q false) t (Function.update known q true)
                (R.erase q) hchild]
              rw [ihc (insert q F) (Function.update driver q false)
                (Function.update seed q true) t (Function.update known q false)
                (R.erase q) hchild]
              rw [iho (insert q F) (Function.update driver q true)
                (Function.update seed q true) t (Function.update known q true)
                (R.erase q) hchild]
              have hchain := condMass_chain_step mu hpos F other q hqF
              rw [condProbBit_eq_closed_or_one_sub mu hpos F other q] at hchain
              have hcoordMean : Lindeberg.cExp mu F (Lindeberg.coord q) seed =
                  1 - condProbClosed mu F seed q := by
                rw [cExp_coord_eq_condProbBit_true]
                have hc := GrandCoupling.condProbClosed_eq_one_sub_open mu F seed q
                  (condNorm_pos hpos F seed)
                rw [GrandCoupling.condProbBit_true_eq_open]
                linarith
              have hcExp := Lindeberg.cExp_decomp hpos F q hqF
                (Lindeberg.coord z) seed
              rw [hcoordMean] at hcExp
              simp only [setOpen, setClosed] at hcExp
              simp only [flipBaseProb, hzq, ite_false, bitWeight]
              by_cases hoq : other q <;>
                simp only [hoq, Bool.false_eq_true, ↓reduceIte] at hchain ⊢ <;>
                rw [hchain, hcExp] <;> ring
      · rw [dite_eq_right hqR]
        by_cases hkq : known q
        · simp only [hkq, ite_true]
          exact iho F driver seed t known R hR
        · simp only [hkq, Bool.false_eq_true, ite_false]
          exact ihc F driver seed t known R hR

lemma flipCrossTripleProb_right_coord_marginal_extendDecisionTreeTriple
    (mu : ConfigSpace E → ℝ) (hpos : ∀ omega, 0 < mu omega)
    (F : Finset E) (driver left rightSeed : ConfigSpace E) (z : E)
    (t : ℕ) (T : DecisionTree E) (known : ConfigSpace E) (R : Finset E)
    (hR : R = Finset.univ \ F) :
    baseSum F rightSeed (fun right => Lindeberg.coord z right *
      flipCrossTripleProb mu F driver left right z
        (extendDecisionTreeTriple (some t) T known R)) =
      Lindeberg.cExp mu F (Lindeberg.coord z) rightSeed *
        condMass mu F left left *
          flipBaseProb mu F driver z
            (extendDecisionTreeTriple (some t) T known R) :=
  flipCrossTripleProb_coord_marginal_extendDecisionTreeTriple
    mu hpos F driver rightSeed left z true t T known R hR

lemma flipCrossTripleProb_left_coord_marginal_extendDecisionTreeTriple
    (mu : ConfigSpace E → ℝ) (hpos : ∀ omega, 0 < mu omega)
    (F : Finset E) (driver leftSeed right : ConfigSpace E) (z : E)
    (t : ℕ) (T : DecisionTree E) (known : ConfigSpace E) (R : Finset E)
    (hR : R = Finset.univ \ F) :
    baseSum F leftSeed (fun left => Lindeberg.coord z left *
      flipCrossTripleProb mu F driver left right z
        (extendDecisionTreeTriple (some t) T known R)) =
      Lindeberg.cExp mu F (Lindeberg.coord z) leftSeed *
        condMass mu F right right *
          flipBaseProb mu F driver z
            (extendDecisionTreeTriple (some t) T known R) :=
  flipCrossTripleProb_coord_marginal_extendDecisionTreeTriple
    mu hpos F driver leftSeed right z false t T known R hR

lemma sum_coord_mul_flipCrossTripleProb_right_extendDecisionTreeTriple
    (mu : ConfigSpace E → ℝ) (hpos : ∀ omega, 0 < mu omega)
    (hmu : ∑ omega, mu omega = 1) (driver left rightSeed : ConfigSpace E)
    (z : E) (t : ℕ) (T : DecisionTree E) (known : ConfigSpace E) :
    (∑ right, Lindeberg.coord z right *
      flipCrossTripleProb mu ∅ driver left right z
        (extendDecisionTreeTriple (some t) T known Finset.univ)) =
      Lindeberg.mean mu (Lindeberg.coord z) * mu left *
        flipBaseProb mu ∅ driver z
          (extendDecisionTreeTriple (some t) T known Finset.univ) := by
  have h := flipCrossTripleProb_right_coord_marginal_extendDecisionTreeTriple
    mu hpos ∅ driver left rightSeed z t T known Finset.univ (by simp)
  rw [Lindeberg.cExp_empty hmu (Lindeberg.coord z) rightSeed] at h
  simpa [baseSum, Agree, condMass, condNorm_empty, hmu] using h

lemma sum_coord_mul_flipCrossTripleProb_left_extendDecisionTreeTriple
    (mu : ConfigSpace E → ℝ) (hpos : ∀ omega, 0 < mu omega)
    (hmu : ∑ omega, mu omega = 1) (driver leftSeed right : ConfigSpace E)
    (z : E) (t : ℕ) (T : DecisionTree E) (known : ConfigSpace E) :
    (∑ left, Lindeberg.coord z left *
      flipCrossTripleProb mu ∅ driver left right z
        (extendDecisionTreeTriple (some t) T known Finset.univ)) =
      Lindeberg.mean mu (Lindeberg.coord z) * mu right *
        flipBaseProb mu ∅ driver z
          (extendDecisionTreeTriple (some t) T known Finset.univ) := by
  have h := flipCrossTripleProb_left_coord_marginal_extendDecisionTreeTriple
    mu hpos ∅ driver leftSeed right z t T known Finset.univ (by simp)
  rw [Lindeberg.cExp_empty hmu (Lindeberg.coord z) leftSeed] at h
  simpa [baseSum, Agree, condMass, condNorm_empty, hmu] using h

/-- If, for every `a`, the `w`-weighted sum of `g a` equals `mean mu w * mu a * c`, then the
double sum of `f a * w b * g a b` factors as `mean mu f * mean mu w * c`. -/
private lemma sum_sum_mul_eq_mean_mul_mean (mu f w : ConfigSpace E → ℝ)
    (g : ConfigSpace E → ConfigSpace E → ℝ) (c : ℝ)
    (h : ∀ a, ∑ b, w b * g a b = Lindeberg.mean mu w * mu a * c) :
    (∑ a, ∑ b, f a * w b * g a b) = Lindeberg.mean mu f * Lindeberg.mean mu w * c := by
  calc
    _ = ∑ a, f a * (∑ b, w b * g a b) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = ∑ a, f a * (Lindeberg.mean mu w * mu a * c) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [h a]
    _ = _ := by
      unfold Lindeberg.mean
      conv_rhs => rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      ring

lemma flipCrossTripleProb_structured_orientations
    (mu : ConfigSpace E → ℝ) (hpos : ∀ omega, 0 < mu omega)
    (hmu : ∑ omega, mu omega = 1) (T : DecisionTree E)
    (seed : ConfigSpace E) (t : ℕ) (z : E) :
    let S := extendDecisionTreeTriple (some t) T seed
      (Finset.univ : Finset E)
    (∑ left, ∑ right,
      T.evalR left * Lindeberg.coord z right *
        flipCrossTripleProb mu ∅ seed left right z S) =
        Lindeberg.mean mu T.evalR *
          Lindeberg.mean mu (Lindeberg.coord z) *
            flipBaseProb mu ∅ seed z S
    ∧
    (∑ left, ∑ right,
      T.evalR right * Lindeberg.coord z left *
        flipCrossTripleProb mu ∅ seed left right z S) =
        Lindeberg.mean mu T.evalR *
          Lindeberg.mean mu (Lindeberg.coord z) *
            flipBaseProb mu ∅ seed z S := by
  dsimp only
  let S := extendDecisionTreeTriple (some t) T seed (Finset.univ : Finset E)
  constructor
  · exact sum_sum_mul_eq_mean_mul_mean mu T.evalR (Lindeberg.coord z)
      (fun left right => flipCrossTripleProb mu ∅ seed left right z S)
      (flipBaseProb mu ∅ seed z S)
      (fun left => sum_coord_mul_flipCrossTripleProb_right_extendDecisionTreeTriple
        mu hpos hmu seed left seed z t T seed)
  · rw [Finset.sum_comm]
    exact sum_sum_mul_eq_mean_mul_mean mu T.evalR (Lindeberg.coord z)
      (fun right left => flipCrossTripleProb mu ∅ seed left right z S)
      (flipBaseProb mu ∅ seed z S)
      (fun right => sum_coord_mul_flipCrossTripleProb_left_extendDecisionTreeTriple
        mu hpos hmu seed seed right z t T seed)

end StatMech.OSSS.AdaptiveCausalKernel
