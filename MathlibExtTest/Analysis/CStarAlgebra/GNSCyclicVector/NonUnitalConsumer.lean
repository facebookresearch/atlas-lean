/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.CStarAlgebra.GNSCyclicVector.NonUnital
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Topology.Instances.Nat

/-!
# The GNS state vector of point evaluation on a nonunital C-zero algebra

Point evaluation at zero on `C₀(ℕ, ℂ)` is positive and has norm one, witnessed by a
finite-support spike. Its GNS vector realizes an imaginary coefficient with the expected
sign. A separate check proves that this coefficient algebra has no left identity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter
open scoped ComplexOrder InnerProductSpace Topology ZeroAtInfty

namespace NonUnitalGNSConsumer

private abbrev A := C₀(ℕ, ℂ)

private instance coefficientOrder : PartialOrder A := CStarAlgebra.spectralOrder _
private instance coefficientStarOrder : StarOrderedRing A := CStarAlgebra.spectralOrderedRing _

/-- The finite-support spike at an arbitrary natural-number coordinate. -/
private def delta (n : ℕ) : A where
  toFun m := if m = n then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    have hne : ∀ᶠ m : ℕ in cocompact ℕ, m ≠ n := by
      filter_upwards
        [(isCompact_singleton : IsCompact ({n} : Set ℕ)).compl_mem_cocompact] with m hm
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hm
    have heq : (fun m : ℕ => if m = n then (1 : ℂ) else 0) =ᶠ[cocompact ℕ]
        (fun _ => 0) := by
      filter_upwards [hne] with m hm
      simp only [if_neg hm]
    exact tendsto_const_nhds.congr' heq.symm

/-- Point evaluation preserves the actual nonunital star-algebra operations. -/
private def evalZeroHom : A →⋆ₙₐ[ℂ] ℂ where
  toFun a := a 0
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- Positivity comes from the stock order class for star-ring homomorphisms. -/
private abbrev evalState : A →ₚ[ℂ] ℂ := PositiveLinearMap.ofClass evalZeroHom

private lemma evalState_apply (a : A) : evalState a = a 0 := rfl

private lemma norm_delta_zero : ‖delta 0‖ = 1 := by
  apply le_antisymm
  · change ‖(delta 0).toBCF‖ ≤ 1
    refine (BoundedContinuousFunction.norm_le (f := (delta 0).toBCF) zero_le_one).2 ?_
    intro n
    change ‖(if n = 0 then (1 : ℂ) else 0)‖ ≤ 1
    by_cases hn : n = 0
    · simp only [if_pos hn, norm_one, le_refl]
    · simp only [if_neg hn, norm_zero, zero_le_one]
  · have h := BoundedContinuousFunction.norm_coe_le_norm (delta 0).toBCF 0
    change ‖(if (0 : ℕ) = 0 then (1 : ℂ) else 0)‖ ≤ ‖delta 0‖ at h
    rw [if_pos rfl, norm_one] at h
    exact h

/-- The spike witnesses the lower bound for the genuine evaluation functional norm. -/
private lemma norm_evalState :
    ‖((PositiveContinuousLinearMap.ofClass evalState : A →P[ℂ] ℂ) : A →L[ℂ] ℂ)‖ = 1 := by
  apply le_antisymm
  · refine (((PositiveContinuousLinearMap.ofClass evalState : A →P[ℂ] ℂ) :
      A →L[ℂ] ℂ)).opNorm_le_bound (M := (1 : ℝ)) zero_le_one ?_
    intro a
    change ‖a 0‖ ≤ 1 * ‖a‖
    rw [one_mul]
    have h := BoundedContinuousFunction.norm_coe_le_norm a.toBCF 0
    change ‖a 0‖ ≤ ‖a.toBCF‖ at h
    rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at h
    exact h
  · have h := ((PositiveContinuousLinearMap.ofClass evalState : A →P[ℂ] ℂ) :
      A →L[ℂ] ℂ).le_opNorm (delta 0)
    have heval : ((PositiveContinuousLinearMap.ofClass evalState : A →P[ℂ] ℂ) :
        A →L[ℂ] ℂ) (delta 0) = 1 := by
      change (if (0 : ℕ) = 0 then (1 : ℂ) else 0) = 1
      exact if_pos rfl
    rw [heval, norm_one, norm_delta_zero, mul_one] at h
    exact h

example : ‖evalState.gnsStateVector norm_evalState‖ = 1 :=
  evalState.gnsStateVector_norm norm_evalState

example :
    evalState.gnsNonUnitalStarAlgHom (Complex.I • delta 0)
        (evalState.gnsStateVector norm_evalState) =
      (evalState.toPreGNS (Complex.I • delta 0) : evalState.GNS) :=
  evalState.gnsStateVector_action norm_evalState _

example :
    ⟪evalState.gnsStateVector norm_evalState,
      evalState.gnsNonUnitalStarAlgHom (Complex.I • delta 0)
        (evalState.gnsStateVector norm_evalState)⟫_ℂ = Complex.I := by
  rw [← evalState.gnsStateVector_realizes norm_evalState (Complex.I • delta 0)]
  change Complex.I * (if (0 : ℕ) = 0 then (1 : ℂ) else 0) = Complex.I
  rw [if_pos rfl, mul_one]

example :
    evalState.gnsStateVector norm_evalState =
      (evalState.toPreGNS (delta 0) : evalState.GNS) := by
  refine (evalState.gnsStateVector_unique norm_evalState
    (evalState.toPreGNS (delta 0) : evalState.GNS) ?_).symm
  intro a
  rw [UniformSpace.Completion.inner_coe, evalState.preGNS_inner_def]
  simp only [PositiveLinearMap.ofPreGNS_toPreGNS, evalState_apply]
  change a 0 = star (if (0 : ℕ) = 0 then (1 : ℂ) else 0) * a 0
  rw [if_pos rfl, star_one, one_mul]

example : ¬ ∃ e : A, ∀ a : A, e * a = a := by
  rintro ⟨e, he⟩
  have heval : ∀ n : ℕ, e n = 1 := by
    intro n
    have h := congrArg (fun a : A => a n) (he (delta n))
    change e n * (if n = n then (1 : ℂ) else 0) = (if n = n then (1 : ℂ) else 0) at h
    rw [if_pos rfl, mul_one] at h
    exact h
  haveI : NeBot (cocompact ℕ) := by
    rw [Filter.cocompact_eq_cofinite]
    infer_instance
  have hz : Tendsto (fun n : ℕ => e n) (cocompact ℕ) (𝓝 (0 : ℂ)) := e.zero_at_infty'
  have h1 : Tendsto (fun n : ℕ => e n) (cocompact ℕ) (𝓝 (1 : ℂ)) :=
    tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n => (heval n).symm)
  exact one_ne_zero (tendsto_nhds_unique h1 hz)

end NonUnitalGNSConsumer
