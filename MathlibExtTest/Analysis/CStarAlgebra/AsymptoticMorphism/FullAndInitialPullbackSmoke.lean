/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.CStarAlgebra.AsymptoticMorphism.InitialEvaluationKernel
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

noncomputable section
open scoped CStarAlgebra ZeroAtInfty
open AsymptoticMorphism AsymptoticMorphism.FullTimePullback
attribute [local instance] AsymptoticAlgebra.cStarAlgebra

namespace MathlibExtTest.FullAndInitialPullback

private abbrev Pair := ℂ × ℂ
private def first : Pair →⋆ₙₐ[ℂ] ℂ := NonUnitalStarAlgHom.fst ℂ ℂ ℂ
private def phi : AsymptoticMorphism Pair ℂ := AsymptoticMorphism.ofHom first
private def sample : Pair := (Complex.I, 2)
private def timeOne : AsymptoticTime := ⟨1, le_rfl⟩
private def timeTwo : AsymptoticTime := ⟨2, by norm_num⟩
private def e : ℂ := (Real.exp (-1) : ℂ)
private def decay (a : ℂ) : C₀(AsymptoticTime, ℂ) :=
  coneTimeEquiv ℂ (CStarKTheory.Cone.endpointLift a)

private theorem decay_one (a : ℂ) : decay a timeOne = a := by
  change coneTimeEquiv ℂ (CStarKTheory.Cone.endpointLift a)
    (⟨1, le_rfl⟩ : AsymptoticTime) = a
  rw [coneTimeEquiv_one, CStarKTheory.Cone.endpointLift_zero]

private theorem decay_two (a : ℂ) : decay a timeTwo = e * a := by
  rw [decay, coneTimeEquiv_apply, CStarKTheory.Cone.endpointLift_apply]
  have ht : (timeHomeomorphNNReal timeTwo : ℝ) = 1 := by
    rw [timeHomeomorphNNReal_apply]
    norm_num [timeTwo]
  rw [ht]
  rfl

-- Both coordinates of the full-time section and the actual extension quotient are exercised.
example : projection phi (setSection phi sample) = sample ∧
    evaluation phi timeTwo (setSection phi sample) = Complex.I ∧
    (extension phi).quotient (setSection phi sample) = sample := by
  refine ⟨projection_setSection phi sample, ?_, ?_⟩
  · rw [evaluation_setSection]
    rfl
  · rw [extension_quotient_apply, projection_setSection]

-- A nonzero vanishing function is retained at the initial time, rather than discarded.
example : projection phi (kernelInclusion phi (decay Complex.I)) = 0 ∧
    evaluation phi timeOne (kernelInclusion phi (decay Complex.I)) = Complex.I ∧
    evaluation phi timeTwo (kernelInclusion phi (decay Complex.I)) = e * Complex.I ∧
    (extension phi).inclusion (decay Complex.I) = kernelInclusion phi (decay Complex.I) := by
  refine ⟨projection_kernelInclusion phi _, ?_, ?_, extension_inclusion_apply phi _⟩
  · rw [evaluation_kernelInclusion, decay_one]
  · rw [evaluation_kernelInclusion, decay_two]

example : evaluation phi timeTwo (kernelInclusion phi (decay Complex.I)) ≠ 0 := by
  rw [evaluation_kernelInclusion, decay_two]
  apply mul_ne_zero _ Complex.I_ne_zero
  have hr : Real.exp (-1) ≠ 0 := ne_of_gt (Real.exp_pos (-1))
  dsimp only [e]
  exact_mod_cast hr

-- The anchored section has initial value zero and a nonzero coefficient at an interior time.
example : evaluation phi timeOne (initialSetSection phi sample).val = 0 ∧
    evaluation phi timeTwo (initialSetSection phi sample).val = (1 - e) * Complex.I ∧
    initialProjection phi (initialSetSection phi sample) = sample := by
  refine ⟨evaluation_initialSetSection phi sample, ?_,
    initialProjection_initialSetSection phi sample⟩
  rw [initialSetSection_val, map_sub, evaluation_setSection, evaluation_kernelInclusion]
  change Complex.I - decay Complex.I timeTwo = (1 - e) * Complex.I
  rw [decay_two]
  ring

private def anchoredBump :
    (ZeroAtInftyContinuousMap.vanishingAt (A := ℂ) timeOne).carrier :=
  ⟨decay Complex.I - decay Complex.I * decay 1, by
    apply (ZeroAtInftyContinuousMap.mem_vanishingAt _ _).2
    change decay Complex.I timeOne - decay Complex.I timeOne * decay 1 timeOne = 0
    simp only [decay_one, mul_one, sub_self]⟩

private def suspendedBump : C₀(Set.Ioo (0 : ℝ) 1, ℂ) :=
  (openIntervalKernelEquiv ℂ).symm anchoredBump

private theorem anchoredBump_two :
    (anchoredBump : C₀(AsymptoticTime, ℂ)) timeTwo = (e - e ^ 2) * Complex.I := by
  change decay Complex.I timeTwo - decay Complex.I timeTwo * decay 1 timeTwo = _
  simp only [decay_two]
  ring

-- The suspension inclusion vanishes at the endpoint and samples f(1/2) at time 2.
example : evaluation phi timeOne (initialSuspensionInclusion phi suspendedBump).val = 0 ∧
    evaluation phi timeTwo (initialSuspensionInclusion phi suspendedBump).val =
        suspendedBump ⟨1 / 2, by constructor <;> norm_num⟩ ∧
    initialProjection phi (initialSuspensionInclusion phi suspendedBump) = 0 := by
  refine ⟨initialSuspensionInclusion_one phi _, ?_,
    initialProjection_initialSuspensionInclusion phi _⟩
  convert initialSuspensionInclusion_apply_of_one_lt phi suspendedBump
    (t := timeTwo) (by norm_num [timeTwo]) using 1; norm_num [timeTwo]

private theorem suspension_two :
    evaluation phi timeTwo (initialSuspensionInclusion phi suspendedBump).val =
      (e - e ^ 2) * Complex.I := by
  let b : (ZeroAtInftyContinuousMap.vanishingAt (A := ℂ)
      (⟨1, le_rfl⟩ : AsymptoticTime)).carrier := anchoredBump
  have hvalue := congrArg
    (fun f : (ZeroAtInftyContinuousMap.vanishingAt (A := ℂ)
        (⟨1, le_rfl⟩ : AsymptoticTime)).carrier =>
      (f : C₀(AsymptoticTime, ℂ)) timeTwo)
    ((openIntervalKernelEquiv ℂ).apply_symm_apply b)
  rw [initialSuspensionInclusion_val, evaluation_kernelInclusion]
  exact hvalue.trans anchoredBump_two

example : evaluation phi timeTwo (initialSuspensionInclusion phi suspendedBump).val ≠ 0 := by
  rw [suspension_two]
  apply mul_ne_zero _ Complex.I_ne_zero
  have he0 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hr : Real.exp (-1) - Real.exp (-1) ^ 2 ≠ 0 := by
    apply ne_of_gt
    nlinarith
  dsimp only [e]
  exact_mod_cast hr

example (t : AsymptoticTime) :
    evaluation phi t (kernelInclusion phi (0 : C₀(AsymptoticTime, ℂ))) = 0 := by
  rw [evaluation_kernelInclusion]
  rfl

end MathlibExtTest.FullAndInitialPullback
