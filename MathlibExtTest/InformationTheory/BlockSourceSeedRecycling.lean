/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.InformationTheory.BlockSourceSeedRecycling
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-! # A correlated binary block source and a failed marginal-only variant -/

namespace MathlibExt.InformationTheory.BlockSourceSeedRecyclingTest
open BlockSourceSeedRecycling PMF Real
open scoped ENNReal

private noncomputable def k : ℝ := -logb 2 (3 / 4)
private theorem cap : (2 : ℝ) ^ (-k) = 3 / 4 := by
  rw [k, neg_neg, rpow_logb] <;> norm_num

-- Conditional on the first bit x, the second copies x with probability 3/4.
private noncomputable def Q (x : Bool) : PMF Bool := ofFintype
  (fun y ↦ ENNReal.ofReal (if y = x then 3 / 4 else 1 / 4)) (by
    cases x <;> norm_num [Fintype.sum_bool, ← ENNReal.ofReal_add])
private theorem q_atom (x y : Bool) : ((Q x) y).toReal = if y = x then 3 / 4 else 1 / 4 := by
  cases x <;> cases y <;> norm_num [Q]
private theorem entropyQ (x : Bool) : HasEntropy k (Q x) := by
  intro y; rw [cap, q_atom]; split_ifs <;> norm_num

private def F (x s : Bool) := x ^^ s
private def G (x t : Bool) := (x,t)

private theorem extF : Extractor 1 0 F := by
  intro P _
  have h (x : Bool) : (uniformFintype Bool).map (F x) = uniformFintype Bool := by
    let e : Bool ≃ Bool := ⟨F x, F x, by cases x <;> decide, by cases x <;> decide⟩
    exact uniform_equiv e
  simp only [run, h, bind_const]; intro E; simp

private theorem extG : Extractor k (1 / 4) G := by
  intro P hP
  have hmass := congrArg ENNReal.toReal P.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool, ENNReal.toReal_add (P.apply_ne_top _) (P.apply_ne_top _),
    ENNReal.toReal_one] at hmass
  have h0 := hP false; have h1 := hP true; rw [cap] at h0 h1
  have h : Close (1 / 4) P (uniformFintype Bool) := by
    intro E; simp only [toOuterMeasure_apply_fintype, Fintype.sum_bool]
    by_cases ht : true ∈ E <;> by_cases hf : false ∈ E <;>
      norm_num [ht,hf, uniformFintype_apply, ENNReal.toReal_add, P.apply_ne_top, abs_le] <;>
      constructor <;> linarith
  have hc := close_mix (uniformFintype Bool) (fun t _ ↦ close_map h (fun x ↦ (x,t)))
  rw [uniform_pair] at hc
  have hr : run G P = (uniformFintype Bool).bind fun t ↦ P.map fun x ↦ (x,t) := bind_comm ..
  rwa [hr]

private theorem hU : HasEntropy 1 (uniformFintype Bool) := by
  intro x; norm_num [uniformFintype_apply]

-- The recycled bit is the second block, not the external seed; the latter remains in the suffix.
example : Close (1/4) (run (recycle F G (Equiv.refl _)) (joint (uniformFintype Bool) Q))
    (uniformFintype (Bool × Bool)) := by
  simpa using two_block (uniformFintype Bool) Q F G (Equiv.refl _) hU (fun x _ ↦ entropyQ x)
    extF extG
example : ((Q false) false).toReal ≠ ((Q true) false).toReal := by norm_num [q_atom]

-- The bound is attained: the first output bit is zero whenever the second input copies
-- the first, an event of probability 3/4. The independent suffix has not repaired this bias.
example : ((run (recycle F G (Equiv.refl _)) (joint (uniformFintype Bool) Q)).toOuterMeasure
    {y | y.1 = false}).toReal = 3 / 4 := by
  norm_num [joint, run, bind_bind, bind_map, toOuterMeasure_apply_fintype, tsum_fintype,
    Fintype.sum_prod_type, Fintype.sum_bool, recycle, F, G, Q, Set.indicator_apply]
  simp [Finset.filter_insert, Finset.filter_singleton]
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

-- The second marginal of the duplicated source really is uniform, so inspecting just that
-- marginal cannot detect that the second-block hypothesis fails.
example : (joint (uniformFintype Bool) PMF.pure).map Prod.snd = uniformFintype Bool := by
  simp [joint, PMF.map_bind, pure_map, bind_pure]

-- If both blocks are the same fair bit, the second marginal is fair, but its conditional
-- law is a point mass. The first output bit then vanishes with certainty; uniform gives 1/2.
example : ¬ Close (1/4) (run (recycle F G (Equiv.refl _))
    (joint (uniformFintype Bool) PMF.pure)) (uniformFintype (Bool × Bool)) := by
  intro h
  let E := {y : Bool × Bool | y.1 = false}
  have hu : ((uniformFintype (Bool × Bool)).toOuterMeasure E).toReal = 1 / 2 := by
    rw [toOuterMeasure_apply_fintype, Fintype.sum_prod_type]
    norm_num [Fintype.sum_bool, E, Set.indicator_apply, Fintype.card_prod]
  let P := run (recycle F G (Equiv.refl _)) (joint (uniformFintype Bool) PMF.pure)
  have ha : (P.toOuterMeasure E).toReal = 1 := by
    norm_num [P, joint, run, bind_bind, pure_map, pure_bind, toOuterMeasure_apply_fintype,
      tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, recycle, F, G, E, Set.indicator_apply]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]; norm_num
  have H := h E; rw [hu,ha] at H; norm_num at H

end MathlibExt.InformationTheory.BlockSourceSeedRecyclingTest
