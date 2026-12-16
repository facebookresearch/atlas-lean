/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntegralFlowBundlesUnitCapacitiesDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.IntegralFlowBundlesUnitCapacities

open IntegralFlowBundles (IntegralFlowBundlesInstance IntegralFlowBundlesFeasible bundleFlow)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Arcs `0 → 2` and `1 → 2` into the sink `2`, from the source `0`, in one bundle of capacity
`1`, with requirement `R`. -/
private abbrev twoArcs (R : ℕ) : IntegralFlowBundlesInstance :=
  (3, [(0, 2), (1, 2)], 0, 2, [([(0, 2), (1, 2)], 1)], R)

/-- One unit on the arc `0 → 2` and nothing elsewhere. -/
private def unit02 : Fin 3 → Fin 3 → ℕ := fun u v => if u = 0 ∧ v = 2 then 1 else 0

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : IntegralFlowBundlesInstance) :
    integralFlowBundlesUnitCapacitiesDec (bitEncode i) = true ↔
      WellFormed i ∧ IntegralFlowBundlesFeasible i := by
  simp [integralFlowBundlesUnitCapacitiesDec, bitDecode_bitEncode]

/-- The two-arc bundle carries the sum of the flows on its two arcs. -/
private theorem bundleFlow_two (f : Fin 3 → Fin 3 → ℕ) :
    bundleFlow [(0, 2), (1, 2)] f = f 0 2 + f 1 2 := by
  unfold bundleFlow
  rw [Finset.sum_filter]
  simp [Fintype.sum_prod_type, Fin.sum_univ_three]

/-- One unit on the arc `0 → 2` meets the requirement `1`. -/
private theorem twoArcs1_feasible : IntegralFlowBundlesFeasible (twoArcs 1) := by
  refine ⟨by decide, by decide, unit02, ?_, ?_, ?_, ?_⟩
  · decide
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    rw [bundleFlow_two]
    decide
  · decide
  · decide

/-- The decision problem accepts the two-arc instance with requirement `1`. -/
example : integralFlowBundlesUnitCapacitiesDec (bitEncode (twoArcs 1)) = true := by
  have hw : WellFormed (twoArcs 1) := by unfold WellFormed IntegralFlowBundles.WellFormed; decide
  simp [integralFlowBundlesUnitCapacitiesDec, bitDecode_bitEncode, hw, twoArcs1_feasible]

/-- The unit bundle caps all flow into the sink at `1`, below the requirement `2`. -/
private theorem twoArcs2_infeasible : ¬ IntegralFlowBundlesFeasible (twoArcs 2) := by
  rintro ⟨hs, ht, f, hzero, hb, -, hR⟩
  have h22 : f 2 2 = 0 := hzero 2 2 (by decide)
  have hcap := hb _ (List.mem_singleton_self _)
  rw [bundleFlow_two] at hcap
  simp only [Fin.sum_univ_three] at hR
  change (2 : ℤ) ≤ (f 0 2 : ℤ) + (f 1 2 : ℤ) + (f 2 2 : ℤ) -
    ((f 2 0 : ℤ) + (f 2 1 : ℤ) + (f 2 2 : ℤ)) at hR
  change f 0 2 + f 1 2 ≤ 1 at hcap
  omega

/-- The decision problem rejects the well-formed two-arc instance with requirement `2`. -/
example : WellFormed (twoArcs 2) ∧
    integralFlowBundlesUnitCapacitiesDec (bitEncode (twoArcs 2)) = false := by
  refine ⟨by unfold WellFormed IntegralFlowBundles.WellFormed; decide, ?_⟩
  simp [integralFlowBundlesUnitCapacitiesDec, bitDecode_bitEncode, twoArcs2_infeasible]

/-- One arc `0 → 1` in a bundle of its own, with requirement `1`. -/
private abbrev single : IntegralFlowBundlesInstance := (2, [(0, 1)], 0, 1, [([(0, 1)], 1)], 1)

/-- The single-arc instance is well formed for the general problem and feasible. -/
private theorem single_general : IntegralFlowBundles.WellFormed single ∧
    IntegralFlowBundlesFeasible single := by
  refine ⟨by unfold IntegralFlowBundles.WellFormed; decide,
    by decide, by decide, fun u v => if u = 0 ∧ v = 1 then 1 else 0, ?_, ?_, ?_, ?_⟩
  · decide
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    unfold bundleFlow
    rw [Finset.sum_filter]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two]
  · decide
  · decide

/-- A bundle must hold exactly two arcs, so the decision problem rejects that instance. -/
example : ¬ WellFormed single ∧
    integralFlowBundlesUnitCapacitiesDec (bitEncode single) = false := by
  have hw : ¬ WellFormed single := by unfold WellFormed IntegralFlowBundles.WellFormed; decide
  exact ⟨hw, by simp [integralFlowBundlesUnitCapacitiesDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a two-arc bundle of capacity `2`. -/
example : ¬ WellFormed
    ((3, [(0, 2), (1, 2)], 0, 2, [([(0, 2), (1, 2)], 2)], 1) : IntegralFlowBundlesInstance) := by
  unfold WellFormed IntegralFlowBundles.WellFormed; decide

/-- Malformed: a bundle listing the same arc twice has only one distinct arc. -/
example : ¬ WellFormed
    ((2, [(0, 1)], 0, 1, [([(0, 1), (0, 1)], 1)], 1) : IntegralFlowBundlesInstance) := by
  unfold WellFormed IntegralFlowBundles.WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : integralFlowBundlesUnitCapacitiesDec [true] = false := by
  have h : bitDecode (α := IntegralFlowBundlesInstance) [true] = none := rfl
  simp [integralFlowBundlesUnitCapacitiesDec, h]

end MetaMathlibExt.Complexity.NPComplete.IntegralFlowBundlesUnitCapacities
