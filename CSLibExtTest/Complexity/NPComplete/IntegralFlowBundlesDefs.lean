/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IntegralFlowBundlesDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.IntegralFlowBundles

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- One arc `0 → 1` from the source `0` to the sink `1`, in one bundle of capacity `1`, with
requirement `R`. -/
private abbrev arcR (R : ℕ) : IntegralFlowBundlesInstance := (2, [(0, 1)], 0, 1, [([(0, 1)], 1)], R)

/-- One unit on the arc `0 → 1` and nothing elsewhere. -/
private def unit01 : Fin 2 → Fin 2 → ℕ := fun u v => if u = 0 ∧ v = 1 then 1 else 0

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : IntegralFlowBundlesInstance) :
    integralFlowBundlesDec (bitEncode i) = true ↔ WellFormed i ∧ IntegralFlowBundlesFeasible i := by
  simp [integralFlowBundlesDec, bitDecode_bitEncode]

/-- A bundle containing only the arc `0 → 1` carries exactly the flow on that arc. -/
private theorem bundleFlow_01 (f : Fin 2 → Fin 2 → ℕ) : bundleFlow [(0, 1)] f = f 0 1 := by
  unfold bundleFlow
  rw [Finset.sum_filter]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two]

/-- One unit on the arc meets the requirement `1`. -/
private theorem arc1_feasible : IntegralFlowBundlesFeasible (arcR 1) := by
  refine ⟨by decide, by decide, unit01, ?_, ?_, ?_, ?_⟩
  · decide
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    rw [bundleFlow_01]
    decide
  · decide
  · decide

/-- The decision problem accepts the one-arc instance with requirement `1`. -/
example : integralFlowBundlesDec (bitEncode (arcR 1)) = true := by
  have hw : WellFormed (arcR 1) := by unfold WellFormed; decide
  simp [integralFlowBundlesDec, bitDecode_bitEncode, hw, arc1_feasible]

/-- The bundle capacity `1` caps the flow into the sink below the requirement `2`. -/
private theorem arc2_infeasible : ¬ IntegralFlowBundlesFeasible (arcR 2) := by
  rintro ⟨hs, ht, f, hzero, hb, -, hR⟩
  have h11 : f 1 1 = 0 := hzero 1 1 (by decide)
  have hcap := hb _ (List.mem_singleton_self _)
  rw [bundleFlow_01] at hcap
  simp only [Fin.sum_univ_two] at hR
  change (2 : ℤ) ≤ (f 0 1 : ℤ) + (f 1 1 : ℤ) - ((f 1 0 : ℤ) + (f 1 1 : ℤ)) at hR
  change f 0 1 ≤ 1 at hcap
  omega

/-- The decision problem rejects the well-formed one-arc instance with requirement `2`. -/
example : WellFormed (arcR 2) ∧ integralFlowBundlesDec (bitEncode (arcR 2)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [integralFlowBundlesDec, bitDecode_bitEncode, arc2_infeasible]

/-- The one arc with no bundle at all. -/
private abbrev unbundled : IntegralFlowBundlesInstance := (2, [(0, 1)], 0, 1, [], 1)

/-- Without bundles the flow is unconstrained, so feasibility alone holds. -/
private theorem unbundled_feasible : IntegralFlowBundlesFeasible unbundled := by
  refine ⟨by decide, by decide, unit01, ?_, ?_, ?_, ?_⟩
  · decide
  · simp
  · decide
  · decide

/-- Well-formedness requires every arc to lie in a bundle, so the decision problem rejects it. -/
example : ¬ WellFormed unbundled ∧ integralFlowBundlesDec (bitEncode unbundled) = false := by
  have hw : ¬ WellFormed unbundled := by unfold WellFormed; decide
  exact ⟨hw, by simp [integralFlowBundlesDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the requirement `0`. -/
example : ¬ WellFormed (arcR 0) := by unfold WellFormed; decide

/-- Malformed: a bundle of capacity `0`. -/
example : ¬ WellFormed ((2, [(0, 1)], 0, 1, [([(0, 1)], 0)], 1) : IntegralFlowBundlesInstance) := by
  unfold WellFormed; decide

/-- Malformed: a bundle naming an arc that is not in the arc list. -/
example : ¬ WellFormed
    ((2, [(0, 1)], 0, 1, [([(0, 1), (1, 0)], 1)], 1) : IntegralFlowBundlesInstance) := by
  unfold WellFormed; decide

/-- Malformed: a loop, and a sink out of range. -/
example : ¬ WellFormed ((2, [(1, 1)], 0, 1, [([(1, 1)], 1)], 1) : IntegralFlowBundlesInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], 0, 2, [([(0, 1)], 1)], 1) : IntegralFlowBundlesInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : integralFlowBundlesDec [true] = false := by
  have h : bitDecode (α := IntegralFlowBundlesInstance) [true] = none := rfl
  simp [integralFlowBundlesDec, h]

end MetaMathlibExt.Complexity.NPComplete.IntegralFlowBundles
