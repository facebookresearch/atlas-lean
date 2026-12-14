/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.MultiplePoint
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Analytic.Linear
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Tests for `MathlibExt.Analysis.Complex.MultiplePoint` -/

namespace MathlibExtTest.Analysis.Complex.MultiplePoint

open Filter Topology MathlibExt.Analysis.Complex.MultiplePoint

/-- The coordinate axes `{z₀ = 0}` and `{z₁ = 0}` of `ℂ²` have distinct germs at the origin. -/
private lemma axis_germ_ne :
    ¬ ({z : Fin 2 → ℂ | z 0 = 0} =ᶠ[𝓝 0] {z : Fin 2 → ℂ | z 1 = 0}) := by
  intro h
  have hc : Continuous fun t : ℂ => (![0, t] : Fin 2 → ℂ) := by fun_prop
  have ht : Tendsto (fun t : ℂ => (![0, t] : Fin 2 → ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    convert (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)) using 2
    ext i
    fin_cases i <;> rfl
  obtain ⟨t, ht1, ht0⟩ := ((ht.eventually h).and self_mem_nhdsWithin).exists
  have : t = 0 := by simpa using ht1
  exact ht0 this

/-- The differential at any point of the `i`th coordinate function on `ℂ²` is the `i`th
coordinate projection. -/
private lemma fderiv_coord (i : Fin 2) (p : Fin 2 → ℂ) :
    fderiv ℂ (fun z : Fin 2 → ℂ => z i) p = ContinuousLinearMap.proj i :=
  (hasFDerivAt_apply i p).fderiv

/-- Non-vacuity: the origin is a transverse multiple point with two sheets of the union of the
coordinate axes `{z₀ z₁ = 0}` in `ℂ²`, a normal crossing. -/
example : IsTransverseMultiplePoint {z : Fin 2 → ℂ | z 0 * z 1 = 0} 0 2 := by
  refine ⟨by simp, ![fun z => z 0, fun z => z 1], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt _,
        by simp, ?_⟩
      intro h0
      have := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ => L (Pi.single 0 1)) h0
      simp [fderiv_coord] at this
    · refine ⟨(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt _,
        by simp, ?_⟩
      intro h0
      have := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ => L (Pi.single 1 1)) h0
      simp [fderiv_coord] at this
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa using axis_germ_ne
    · intro h
      exact axis_germ_ne (by simpa using h.symm)
    · exact absurd rfl hij
  · have hV : {z : Fin 2 → ℂ | z 0 * z 1 = 0} =
        ⋃ i, {z | (![fun z => z 0, fun z => z 1] : Fin 2 → (Fin 2 → ℂ) → ℂ) i z = 0} := by
      ext z
      simp [mul_eq_zero, Fin.exists_fin_two]
    rw [hV]
  · have hD : (fun i => fderiv ℂ
        ((![fun z => z 0, fun z => z 1] : Fin 2 → (Fin 2 → ℂ) → ℂ) i) 0) =
        ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1] := by
      ext i : 1
      fin_cases i <;> simp [fderiv_coord]
    rw [hD, LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ => L (Pi.single 0 1)) hst
    have h1 := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] ℂ => L (Pi.single 1 1)) hst
    simp at h0 h1
    exact ⟨h0, h1⟩

/-- A point of a subset of `ℂ²` is never a transverse multiple point with three sheets. -/
example (V : Set (Fin 2 → ℂ)) (p : Fin 2 → ℂ) : ¬ IsTransverseMultiplePoint V p 3 :=
  fun h => by have := h.le; omega

end MathlibExtTest.Analysis.Complex.MultiplePoint
