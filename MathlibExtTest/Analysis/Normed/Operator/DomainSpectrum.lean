/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Normed.Operator.DomainSpectrum
public import Mathlib.Analysis.Complex.Basic

/-!
# Tests for the spectra of an operator with a domain

A scalar operator on the whole space has the expected point spectrum.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Normed.Operator.DomainSpectrum

open MathlibExt.Analysis.DomainSpectrum

/-- On the line, the point spectrum of `a • id` with the whole space as its domain is `{a}`. -/
example (a : ℂ) :
    pointSpectrumOf (⊤ : Submodule ℂ ℂ) (a • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) = {a} := by
  ext lam
  constructor
  · rintro ⟨x, -, hx0, hx⟩
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at hx
    exact Set.mem_singleton_iff.2 (by
      have := mul_right_cancel₀ hx0 hx
      exact this.symm)
  · rintro rfl
    exact ⟨1, Submodule.mem_top, one_ne_zero, by simp⟩

end MathlibExtTest.Analysis.Normed.Operator.DomainSpectrum
