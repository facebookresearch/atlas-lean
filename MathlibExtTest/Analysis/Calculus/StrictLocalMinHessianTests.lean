/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.StrictLocalMinHessian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Regression checks for the multivariable strict second-derivative test. -/

open Filter Set
open scoped Topology

namespace StrictLocalMinHessianTests

private abbrev Plane := Fin 2 → ℝ

private noncomputable def p₀ : Plane →L[ℝ] ℝ := ContinuousLinearMap.proj 0

private noncomputable def pSum : Plane →L[ℝ] ℝ := p₀ + ContinuousLinearMap.proj 1

private def center : Plane := fun _ => 1

-- (x₀ - 1)² + (x₀ + x₁ - 2)² has Hessian [[4, 2], [2, 2]].
private noncomputable def q (x : Plane) : ℝ := (p₀ x - 1) ^ 2 + (pSum x - 2) ^ 2

private theorem q_fderiv (x : Plane) :
    fderiv ℝ q x = (2 * (p₀ x - 1)) • p₀ + (2 * (pSum x - 2)) • pSum := by
  have ha : HasFDerivAt (fun y => p₀ y - 1) p₀ x := p₀.hasFDerivAt.sub_const 1
  have hb : HasFDerivAt (fun y => pSum y - 2) pSum x := pSum.hasFDerivAt.sub_const 2
  unfold q
  simpa [two_smul, two_mul] using ((ha.pow 2).fun_add (hb.pow 2)).fderiv

private theorem q_hessian (x v w : Plane) :
    fderiv ℝ (fderiv ℝ q) x v w = 2 * p₀ v * p₀ w + 2 * pSum v * pSum w := by
  have ha : HasFDerivAt (fun y => p₀ y - 1) p₀ x := p₀.hasFDerivAt.sub_const 1
  have hb : HasFDerivAt (fun y => pSum y - 2) pSum x := pSum.hasFDerivAt.sub_const 2
  have h := ((ha.const_mul 2).smul_const p₀).fun_add ((hb.const_mul 2).smul_const pSum)
  rw [show fderiv ℝ q = _ from funext q_fderiv, h.fderiv]
  simp [mul_assoc]

private theorem coordinates_eq {v w : Plane} (h₀ : p₀ v = p₀ w) (hSum : pSum v = pSum w) : v = w := by
  change v 0 = w 0 at h₀
  have hs : v 0 + v 1 = w 0 + w 1 := hSum
  funext i
  fin_cases i
  · exact h₀
  · exact add_left_cancel (h₀ ▸ hs)

private theorem center_ne_zero : center ≠ 0 := by
  intro h
  have h₀ := congrFun h 0
  norm_num [center] at h₀

-- A single downward spike off the neighborhood: the conclusion must not be global.
open Classical in
private noncomputable def localQ (x : Plane) : ℝ := if x = 0 then -1 else q x

private theorem localQ_eventuallyEq : localQ =ᶠ[𝓝 center] q := by
  have h : ({0}ᶜ : Set Plane) ∈ 𝓝 center :=
    isOpen_compl_singleton.mem_nhds (mem_compl_singleton_iff.mpr center_ne_zero)
  filter_upwards [h] with x hx
  exact ite_eq_right (mem_compl_singleton_iff.mp hx)

-- Independent check of strictness, by the zeros of the two squares.
example : ∀ᶠ x in 𝓝[≠] center, localQ center < localQ x := by
  filter_upwards [localQ_eventuallyEq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with x heq hne
  rw [localQ_eventuallyEq.eq_of_nhds, heq]
  have h₀ : p₀ center = 1 := rfl
  have hSum : pSum center = 2 := by norm_num [pSum, p₀, center]
  have h : p₀ x - 1 ≠ 0 ∨ pSum x - 2 ≠ 0 := by
    by_contra! hz
    exact (mem_compl_singleton_iff.mp hne) (coordinates_eq
      (by linarith [hz.1, h₀]) (by linarith [hz.2, hSum]))
  rcases h with h | h
  · simpa [q, h₀, hSum] using add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h)
      (sq_nonneg (pSum x - 2))
  · simpa [q, h₀, hSum] using add_pos_of_nonneg_of_pos (sq_nonneg (p₀ x - 1))
      (sq_pos_of_ne_zero h)

example : localQ 0 = -1 ∧ localQ center = 0 := by
  have hSum : pSum center = 2 := by norm_num [pSum, p₀, center]
  simp [localQ, center_ne_zero, q, show p₀ center = 1 from rfl, hSum]

example : ¬ ContinuousAt localQ 0 := by
  intro hc
  have hlt : ∀ᶠ x in 𝓝 (0 : Plane), localQ x < 0 :=
    hc.eventually_lt continuousAt_const (by norm_num [localQ])
  have hne : ∀ᶠ x in 𝓝[≠] (0 : Plane), x ≠ 0 := self_mem_nhdsWithin
  obtain ⟨x, hneg, hx⟩ := ((hlt.filter_mono nhdsWithin_le_nhds).and hne).exists
  rw [localQ, ite_eq_right hx] at hneg
  exact hneg.not_ge (add_nonneg (sq_nonneg _) (sq_nonneg _))

-- The mixed entry is nonzero, and the unpatched quadratic is not stationary at zero.
example : fderiv ℝ (fderiv ℝ q) center (Pi.single 0 1) (Pi.single 1 1) = 2 := by
  norm_num [q_hessian, pSum, p₀, Pi.single_apply]

example : fderiv ℝ q 0 ≠ 0 := by
  intro h
  have h₀ := congrArg (fun L : Plane →L[ℝ] ℝ => L (Pi.single 0 1)) h
  norm_num [q_fderiv, pSum, p₀, Pi.single_apply] at h₀

-- In dimension zero the punctured comparison has no points to check.
example (f : (Fin 0 → ℝ) → ℝ) (x : Fin 0 → ℝ) : ∀ y ≠ x, f x < f y := by
  intro y hy
  exact (hy (Subsingleton.elim y x)).elim

example : IsStrictLocalMin (fun _ : Fin 0 → ℝ => (3 : ℝ)) (0 : Fin 0 → ℝ) := by
  apply MetaMathlibExt.isStrictLocalMin_of_posDef_secondFDeriv contDiff_const.contDiffAt
  · exact fderiv_const_apply 3
  · intro v hv
    exact (hv (Subsingleton.elim v 0)).elim

-- Client: only C² at the nonzero center is needed, despite the downward spike at zero.
example : IsStrictLocalMin localQ center := by
  have hq : ContDiff ℝ 2 q := by
    have h₀ : ContDiff ℝ 2 p₀ := p₀.contDiff
    have hSum : ContDiff ℝ 2 pSum := pSum.contDiff
    unfold q
    fun_prop
  have h₀ : p₀ center = 1 := rfl
  have hSum : pSum center = 2 := by norm_num [pSum, p₀, center]
  apply MetaMathlibExt.isStrictLocalMin_of_posDef_secondFDeriv
    (hq.contDiffAt.congr_of_eventuallyEq localQ_eventuallyEq)
  · simp [localQ_eventuallyEq.fderiv_eq, q_fderiv, h₀, hSum]
  · intro v hv
    rw [localQ_eventuallyEq.fderiv.fderiv_eq, q_hessian]
    by_cases h : p₀ v = 0
    · have h' : pSum v ≠ 0 := by
        intro heq
        exact hv (coordinates_eq (by simpa using h) (by simpa using heq))
      nlinarith [sq_pos_of_ne_zero h']
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (pSum v)]

end StrictLocalMinHessianTests
