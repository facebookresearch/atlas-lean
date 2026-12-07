/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import all MathlibExt.Analysis.Calculus.ContDiffTaylorAlgebra.Substitution

/-! # Nonanalytic input for smooth Taylor quotient pullback -/

open scoped ContDiff
open ContDiffTaylor MvPolynomial

noncomputable section

namespace SmoothTaylorNonanalyticTest

local notation "E[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "S[" n "]" => smoothFunctions (E[n])

private def mixedMap (y : E[2]) : E[1] := WithLp.toLp 2 (fun _ ↦ 3 + y 0 * y 1)

private theorem mixedMap_smooth : ContDiff ℝ ∞ mixedMap := by
  apply contDiff_piLp'
  intro i
  exact contDiff_const.add
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))

private abbrev center : E[1] := mixedMap 0
private abbrev inc : S[1] := increment center 0
private abbrev mixed : S[2] := increment 0 0 * increment 0 1

private def pull : S[1] →ₐ[ℝ] S[2] :=
  Subalgebra.functionPrecomp (smoothFunctions E[1]) (smoothFunctions E[2]) mixedMap
    (fun f ↦ (show ContDiff ℝ ∞ f.val from f.property).comp mixedMap_smooth)

private def flatPart {n : ℕ} (h : S[n]) : S[n] :=
  ⟨fun y ↦ expNegInvGlue (h.val y),
    expNegInvGlue.contDiff.comp (show ContDiff ℝ ∞ h.val from h.property)⟩

private def fixture {n : ℕ} (h : S[n]) : S[n] := (3 + h) ^ 2 + flatPart h

private theorem flatPart_mem_pow {n : ℕ} (x : E[n]) (h : S[n]) (k : ℕ)
    (hh : h ∈ coordinateIdeal x) : flatPart h ∈ coordinateIdeal x ^ k := by
  let factor : S[n] := ⟨fun y ↦ (Polynomial.X ^ k : Polynomial ℝ).eval (h.val y)⁻¹ *
      expNegInvGlue (h.val y),
    (expNegInvGlue.contDiff_polynomial_eval_inv_mul (Polynomial.X ^ k)).comp
      (show ContDiff ℝ ∞ h.val from h.property)⟩
  have heq : flatPart h = h ^ k * factor := by
    apply Subtype.ext
    funext y
    change expNegInvGlue (h.val y) = (h.val y) ^ k *
      ((Polynomial.X ^ k : Polynomial ℝ).eval (h.val y)⁻¹ * expNegInvGlue (h.val y))
    by_cases hy : h.val y ≤ 0
    · simp [expNegInvGlue.zero_of_nonpos hy]
    · rw [Polynomial.eval_pow, Polynomial.eval_X, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ (ne_of_gt (lt_of_not_ge hy)), one_pow, one_mul]
  rw [heq]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hh k)

private theorem taylor_fixture {n : ℕ} (x : E[n]) (h : S[n]) (k : ℕ)
    (hh : h ∈ coordinateIdeal x) :
    taylorAlgHom x k (fixture h) = (3 + taylorAlgHom x k h) ^ 2 := by
  have hzero : taylorAlgHom x k (flatPart h) = 0 :=
    RingHom.mem_ker.mp ((ker_taylorAlgHom x k).symm ▸ flatPart_mem_pow x h (k + 1) hh)
  simp only [fixture, map_add, map_pow, map_ofNat, hzero, add_zero]

private theorem inc_mem : inc ∈ coordinateIdeal center := by
  apply (mem_coordinateIdeal_iff center inc).mpr
  change (center - center) 0 = 0
  simp

private theorem mixed_mem : mixed ∈ coordinateIdeal (0 : E[2]) := by
  apply (mem_coordinateIdeal_iff 0 mixed).mpr
  change ((0 : E[2]) - 0) 0 * ((0 : E[2]) - 0) 1 = 0
  simp

private theorem pull_inc : pull inc = mixed := by
  apply Subtype.ext
  funext y
  change (mixedMap y - mixedMap 0) 0 = (y - 0) 0 * (y - 0) 1
  rw [PiLp.sub_apply, sub_zero]
  change (3 + y 0 * y 1) - (3 + (0 : E[2]) 0 * (0 : E[2]) 1) = _
  simp

private theorem pull_fixture : pull (fixture inc) = fixture mixed := by
  rw [← pull_inc]
  apply Subtype.ext
  funext y
  rfl

/-- The target input is nonanalytic at the actual image point of the source origin. -/
example : ¬ AnalyticAt ℝ (fixture inc).val center := by
  intro ha
  let line : ℝ →L[ℝ] E[1] :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  let shift : ℝ → E[1] := fun t ↦ line t + center
  have hshift : AnalyticAt ℝ shift 0 := (line.analyticAt 0).add analyticAt_const
  have hat : AnalyticAt ℝ (fixture inc).val (shift 0) := by simpa [shift] using ha
  have hp : AnalyticAt ℝ (fun t : ℝ ↦ (3 + t) ^ 2) 0 :=
    (analyticAt_const.add analyticAt_id).pow 2
  have hb := (hat.comp hshift).sub hp
  have hfun : ((fixture inc).val ∘ shift) - (fun t : ℝ ↦ (3 + t) ^ 2) = expNegInvGlue := by
    funext t
    have ht : (line t) 0 = t := by simp [line, PiLp.smul_apply]
    change (3 + (line t + center - center) 0) ^ 2 +
      expNegInvGlue ((line t + center - center) 0) - (3 + t) ^ 2 = _
    simp [ht]
  exact expNegInvGlue.not_analyticAt_zero (hfun ▸ hb)

private abbrev mixedPoly : MvPolynomial (Fin 2) ℝ := X 0 * X 1
private abbrev mixedClass (k : ℕ) : TaylorQuotient 2 k := Ideal.Quotient.mk _ mixedPoly

private theorem taylor_mixed (k : ℕ) : taylorAlgHom (0 : E[2]) k mixed = mixedClass k := by
  simp only [mixed, map_mul, taylorAlgHom_increment, mixedClass, mixedPoly]

private theorem mixedClass_nonzero : mixedClass 2 ≠ 0 := by
  intro hz
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp hz
  have heq : mixedPoly = monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) 1 := by
    simp only [mixedPoly, X, monomial_mul_monomial, one_mul]
  change mixedPoly ∈ idealOfVars (Fin 2) ℝ ^ 3 at hm
  rw [heq, monomial_mem_pow_idealOfVars_iff _ _ one_ne_zero] at hm
  norm_num [Finsupp.degree_single] at hm

private theorem mixedContribution_nonzero : (6 : TaylorQuotient 2 2) * mixedClass 2 ≠ 0 := by
  intro hz
  let scale := algebraMap ℝ (TaylorQuotient 2 2)
  have hu : scale (6⁻¹ : ℝ) * 6 = 1 := by
    rw [← map_ofNat scale 6, ← map_mul]
    norm_num
  apply mixedClass_nonzero
  calc
    mixedClass 2 = (scale (6⁻¹ : ℝ) * 6) * mixedClass 2 := by rw [hu, one_mul]
    _ = 0 := by rw [mul_assoc, hz, mul_zero]

private theorem mixedClass_sq : mixedClass 2 ^ 2 = 0 := by
  rw [← map_pow]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  let I := idealOfVars (Fin 2) ℝ
  have hx (i : Fin 2) : X i ∈ I := Ideal.mem_span_range_self
  change mixedPoly ^ 2 ∈ I ^ 3
  rw [mixedPoly, mul_pow]
  have hh := Ideal.mul_mem_mul (Ideal.pow_mem_pow (hx 0) 2) (Ideal.pow_mem_pow (hx 1) 2)
  rw [← pow_add] at hh
  exact Ideal.pow_le_pow_right (by decide : 3 ≤ 2 + 2) hh

private theorem mixedClass_order_one : mixedClass 1 = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change X (0 : Fin 2) * X 1 ∈ idealOfVars (Fin 2) ℝ ^ 2
  rw [pow_two]
  exact Ideal.mul_mem_mul Ideal.mem_span_range_self Ideal.mem_span_range_self

private theorem pullback_read (k : ℕ) :
    taylorQuotientPullback mixedMap_smooth (0 : E[2]) k
      (taylorAlgHom center k (fixture inc)) = (3 + mixedClass k) ^ 2 := by
  have hX : taylorQuotientPullback mixedMap_smooth (0 : E[2]) k
      (Ideal.Quotient.mk (idealOfVars (Fin 1) ℝ ^ (k + 1)) (X 0)) = mixedClass k := by
    change smoothQuotientAlgEquiv (0 : E[2]) k
      (smoothQuotientPullback mixedMap_smooth (0 : E[2]) k
        ((smoothQuotientAlgEquiv center k).symm (Ideal.Quotient.mk _ (X 0)))) = _
    rw [smoothQuotientAlgEquiv_symm_mk, aeval_X, smoothQuotientPullback_mk,
      smoothQuotientAlgEquiv_mk]
    change taylorAlgHom (0 : E[2]) k (pull inc) = mixedClass k
    rw [pull_inc, taylor_mixed]
  rw [taylor_fixture center inc k inc_mem, map_pow, map_add, map_ofNat,
    taylorAlgHom_increment, hX]

private theorem direct_read (k : ℕ) :
    taylorAlgHom (0 : E[2]) k (pull (fixture inc)) = (3 + mixedClass k) ^ 2 := by
  rw [pull_fixture, taylor_fixture _ _ _ mixed_mem, taylor_mixed]

private theorem square_read : (3 + mixedClass 2) ^ 2 = 9 + 6 * mixedClass 2 := by
  calc
    _ = 9 + 6 * mixedClass 2 + mixedClass 2 ^ 2 := by ring
    _ = _ := by rw [mixedClass_sq, add_zero]

/-- Pullback of the target Taylor class and direct Taylor evaluation of the actual smooth
composite each retain the mixed coefficient at order two. -/
example :
    taylorQuotientPullback mixedMap_smooth (0 : E[2]) 2
      (taylorAlgHom center 2 (fixture inc)) = 9 + 6 * mixedClass 2 ∧
    taylorAlgHom (0 : E[2]) 2 (pull (fixture inc)) = 9 + 6 * mixedClass 2 ∧
    6 * mixedClass 2 ≠ 0 :=
  ⟨(pullback_read 2).trans square_read, (direct_read 2).trans square_read,
    mixedContribution_nonzero⟩

/-- The native quotient factor kills the same mixed class; both order-one readbacks retain
only the scalar value. -/
example :
    (Ideal.Quotient.factorₐ ℝ (Ideal.pow_le_pow_right (by decide : 2 ≤ 3)) :
        TaylorQuotient 2 2 →ₐ[ℝ] TaylorQuotient 2 1)
      (taylorQuotientPullback mixedMap_smooth (0 : E[2]) 2
        (taylorAlgHom center 2 (fixture inc))) = 9 ∧
    taylorQuotientPullback mixedMap_smooth (0 : E[2]) 1
      (taylorAlgHom center 1 (fixture inc)) = 9 ∧
    taylorAlgHom (0 : E[2]) 1 (pull (fixture inc)) = 9 := by
  have h := mixedClass_order_one
  constructor
  · rw [pullback_read, map_pow, map_add, map_ofNat]
    change (3 + mixedClass 1) ^ 2 = _
    norm_num [h]
  · constructor
    · norm_num only [pullback_read, h, add_zero, Nat.reducePow]
    · norm_num only [direct_read, h, add_zero, Nat.reducePow]

end SmoothTaylorNonanalyticTest
