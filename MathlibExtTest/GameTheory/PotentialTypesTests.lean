/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PotentialGameComparison
import MathlibExt.GameTheory.PotentialTypes

open MathlibExt.GameTheory.PotentialGame

private noncomputable def level (s : Unit → Bool) : ℝ :=
  if s () then 1 else 0

private noncomputable def doubledCost (_ : Unit) (s : Unit → Bool) : ℝ :=
  2 * level s

-- Costs 0 and 2 have the same strict comparisons as potentials 0 and 1, including ties.
example : IsOrdinalPotential doubledCost level := by
  refine isOrdinalPotential_iff_forall_eq_off.mpr ?_
  intro i s t _
  cases i
  cases hs : s () <;> cases ht : t () <;> norm_num [doubledCost, level, hs, ht]

-- Flat costs admit a nonconstant generalized ordinal potential, but not an ordinal one.
example : IsGeneralizedOrdinalPotential (fun _ _ => 0) level := by
  exact isGeneralizedOrdinalPotential_iff_forall_update.mpr fun _ _ _ h => (lt_irrefl 0 h).elim

example : ¬ IsOrdinalPotential (fun _ _ => 0) level := by
  intro h
  have hst := isOrdinalPotential_iff_forall_eq_off.mp h () (fun _ => true) (fun _ => false)
    (fun j hj => (hj (Subsingleton.elim j ())).elim)
  norm_num [level] at hst

-- The move from cost 2 to cost 0 leaves a constant potential unchanged, so it is not ordinal.
example : ¬ IsOrdinalPotential doubledCost (fun _ => 0) := by
  intro h
  have hst := isOrdinalPotential_iff_forall_eq_off.mp h () (fun _ => true) (fun _ => false)
    (fun j hj => (hj (Subsingleton.elim j ())).elim)
  norm_num [doubledCost, level] at hst

-- A genuine cost improvement from 2 to 0 decreases the potential from 1 to 0.
example : IsGeneralizedOrdinalPotential doubledCost level := by
  refine isGeneralizedOrdinalPotential_iff_forall_update.mpr ?_
  intro s i a
  cases i
  cases hs : s () <;> cases a <;> norm_num [doubledCost, level, hs]

-- The same cost improvement cannot leave the potential flat.
example : ¬ IsGeneralizedOrdinalPotential doubledCost (fun _ => 0) := by
  intro h
  have hlt := isGeneralizedOrdinalPotential_iff_forall_update.mp h (fun _ => true) () false
  norm_num [doubledCost, level] at hlt

private noncomputable def actionValue (a : Bool) : ℝ :=
  if a then 1 else 0

private noncomputable def twoPotential (s : Bool → Bool) : ℝ :=
  actionValue (s false) + actionValue (s true)

private noncomputable def twoWeights (i : Bool) : ℝ :=
  if i then 3 else 2

private noncomputable def twoCost (i : Bool) (s : Bool → Bool) : ℝ :=
  (if i then 3 else 2) * actionValue (s i)

-- The two players have cost changes ±2 and ±3, respectively, for potential changes ±1.
-- No-op deviations have zero change for both quantities.
example : IsWeightedPotential twoCost twoPotential twoWeights := by
  refine isWeightedPotential_iff_isExactPotential_div.mpr ⟨?_, ?_⟩
  · intro i
    cases i <;> norm_num [twoWeights]
  · refine isExactPotential_iff_forall_eq_off.mpr ?_
    intro i s t h
    cases i
    · have hother := h true (by decide)
      cases hs : s false <;> cases ht : t false <;>
        norm_num [twoCost, twoWeights, twoPotential, actionValue, hs, ht, hother]
    · have hother := h false (by decide)
      cases hs : s true <;> cases ht : t true <;>
        norm_num [twoCost, twoWeights, twoPotential, actionValue, hs, ht, hother]

-- Even when both differences always vanish, a zero or negative weight is not allowed.
example (w : ℝ) (hw : w ≤ 0) :
    ¬ IsWeightedPotential (fun _ _ => 0) (fun _ : Unit → Bool => 0) (fun _ => w) := by
  intro h
  exact (not_lt_of_ge hw) ((isWeightedPotential_iff_isExactPotential_div.mp h).1 ())

-- Independent unit-weight check: for costs 2 and 0 this move changes cost by -2,
-- not by the potential change -1.
private theorem doubledCost_not_unitWeighted : ¬ IsWeightedPotential doubledCost level (fun _ => 1) := by
  intro h
  have hexact := (isWeightedPotential_iff_isExactPotential_div.mp h).2
  have hchange := isExactPotential_iff_forall_eq_off.mp hexact () (fun _ => true) (fun _ => false)
    (fun j hj => (hj (Subsingleton.elim j ())).elim)
  norm_num [doubledCost, level] at hchange

-- Client: unit-weight failure rules out exactness, despite the aligned strict comparisons.
example : ¬ IsExactPotential doubledCost level :=
  fun h => doubledCost_not_unitWeighted (isWeightedPotential_one_iff_isExactPotential.mpr h)

-- Client: a unit-weight potential whose costs are shifted by 3 is exact as well.
example : IsExactPotential (fun _ s => level s + 3) level := by
  apply isWeightedPotential_one_iff_isExactPotential.mp
  refine isWeightedPotential_iff_isExactPotential_div.mpr ⟨fun _ => zero_lt_one, ?_⟩
  refine isExactPotential_iff_forall_eq_off.mpr ?_
  intro i s t _
  cases i
  cases hs : s () <;> cases ht : t () <;> norm_num [level, hs, ht]
