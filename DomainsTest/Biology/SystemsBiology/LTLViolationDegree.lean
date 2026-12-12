/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.LTLViolationDegree

/-! # Tests for finite numerical traces and distances in formula space -/

open Cslib.LTL Set SystemsBiology
open scoped ENNReal

namespace SystemsBiology.NumericalTraceTest

private def singletonTrace : NumericalTrace 0 1 where
  sample _ := (7, fun _ => 4, fun _ => 0)
  time_strictMono := fun _ _ h => False.elim (by omega)

private noncomputable def threshold : Formula (NumericalAtom 1 1) :=
  .atom ⟨AffineMap.const ℝ _ (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 1)).toAffineMap, true⟩

private noncomputable def point (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => r)

-- A final-state next step observes the final state, not an unavailable successor.
example : point (-1) ∈ singletonTrace.satisfactionDomain (.next threshold) := by
  change (-1 : ℝ) < 0
  norm_num

-- Until can stop immediately, so a false guard does not invalidate the singleton witness.
example : point (-1) ∈ singletonTrace.satisfactionDomain (.until .bot threshold) := by
  change _ ∈ singletonTrace.satisfactionDomainAt 0 _
  rw [NumericalTrace.satisfactionDomainAt_until]
  simp only [mem_iUnion, exists_prop, mem_inter_iff, mem_iInter]
  refine ⟨0, le_rfl, ?_, fun _ _ hk => False.elim (by omega)⟩
  change (-1 : ℝ) < 0
  norm_num

-- The strict halfspace excludes the origin, which nevertheless has zero violation.
example : singletonTrace.violationDegree threshold (point 0) = 0 ∧
    point 0 ∉ singletonTrace.satisfactionDomain threshold := by
  constructor
  · apply (singletonTrace.violationDegree_eq_zero_iff_mem_closure threshold _).mpr
    have maps : MapsTo point (Iio 0) (singletonTrace.satisfactionDomain threshold) :=
      fun _ hr => hr
    have hc : Continuous point :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ => continuous_id)
    apply maps.closure hc
    simpa only [closure_Iio] using (show (0 : ℝ) ∈ Iic 0 from le_rfl)
  · exact lt_irrefl (0 : ℝ)

-- A rising concentration crosses a parameterized threshold only on the second sample.
private noncomputable def rising : NumericalTrace 1 1 where
  sample i := (i.val, fun _ => if i = 0 then 2 else 10, fun _ => 0)
  time_strictMono _ _ h := Nat.cast_lt.mpr h

private noncomputable def aboveThreshold : Formula (NumericalAtom 1 1) :=
  let level : NumericalSample 1 →ₗ[ℝ] ℝ :=
    (LinearMap.proj (0 : Fin 1)).comp ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _))
  .atom ⟨AffineMap.const ℝ _ (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 1)).toAffineMap -
    (level.smulRight (AffineMap.const ℝ _ (1 : ℝ))).toAffineMap, true⟩

example : point 7 ∉ rising.satisfactionDomain aboveThreshold ∧
    point 7 ∈ rising.satisfactionDomain aboveThreshold.eventually := by
  constructor
  · change ¬ ((7 : ℝ) - (2 : ℝ) • (1 : ℝ) < 0)
    norm_num
  · rw [NumericalTrace.satisfactionDomain, NumericalTrace.satisfactionDomainAt_eventually]
    refine mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨by decide, ?_⟩⟩
    change (7 : ℝ) - (10 : ℝ) • (1 : ℝ) < 0
    norm_num

-- No satisfying instantiation means infinite violation and zero satisfaction, not zero distance.
example (T : NumericalTrace 2 1) (y : EuclideanSpace ℝ (Fin 1)) :
    T.violationDegree .bot y = ∞ ∧ T.satisfactionDegree .bot y = 0 := by
  have h : T.satisfactionDomain (.bot : Formula (NumericalAtom 1 1)) = ∅ := by
    change T.satisfactionDomainAt 0 (.not .top) = ∅
    rw [NumericalTrace.satisfactionDomainAt_not, NumericalTrace.satisfactionDomainAt_top,
      compl_univ]
  exact ⟨(T.violationDegree_eq_top_iff _ y).mpr h, (T.satisfactionDegree_eq_zero_iff _ y).mpr h⟩

end SystemsBiology.NumericalTraceTest
