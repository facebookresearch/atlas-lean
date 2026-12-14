/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.SpectralObject.HasSpectralSequence

/-!
# Reversing a spectral-object sequence recipe

Reversing the four interval endpoints and negating the cohomological degree
gives a recipe over the order-dual index type with the reversed page shapes.
Every incidence and adjacent-page condition follows from the recipe.
-/

@[expose] public section

open CategoryTheory

universe uI uK

namespace CategoryTheory.Abelian.SpectralObject.SpectralSequenceDataCore

variable {I : Type uI} [Preorder I] {K : Type uK}
  {c : ℤ → ComplexShape K} {r₀ : ℤ}

/-- Reverse the four interval endpoints in the order-dual index
type, negate the degree, and reverse the page shape. -/
protected def op (data : SpectralSequenceDataCore I c r₀) :
    SpectralSequenceDataCore Iᵒᵈ (fun r => (c r).symm) r₀ where
  deg pq := -data.deg pq
  i₀ r pq hr := data.i₃ r pq hr
  i₁ pq := data.i₂ pq
  i₂ pq := data.i₁ pq
  i₃ r pq hr := data.i₀ r pq hr
  le₀₁ r pq hr := data.le₂₃ r pq hr
  le₁₂ pq := data.le₁₂ pq
  le₂₃ r pq hr := data.le₀₁ r pq hr
  hc r pq pq' hpq hr := by
    have h := data.hc r pq' pq hpq hr
    omega
  hc₀₂ r pq pq' hpq hr := (data.hc₁₃ r pq' pq hpq hr).symm
  hc₁₃ r pq pq' hpq hr := (data.hc₀₂ r pq' pq hpq hr).symm
  antitone_i₀ r r' pq hr hrr' := data.monotone_i₃ r r' pq hr hrr'
  monotone_i₃ r r' pq hr hrr' := data.antitone_i₀ r r' pq hr hrr'
  i₀_prev r r' pq pq' hpq hrr' hr := data.i₃_next r r' pq' pq hpq hrr' hr
  i₃_next r r' pq pq' hpq hrr' hr := data.i₀_prev r r' pq' pq hpq hrr' hr

/-- The reversed recipe retains the position and negates exactly
its cohomological degree. -/
@[simp]
theorem op_deg (data : SpectralSequenceDataCore I c r₀) (pq : K) :
    data.op.deg pq = -data.deg pq := rfl

/-- The reversed interval has the endpoints in the order
`i₃,i₂,i₁,i₀`, viewed in the order-dual index type. -/
@[simp]
theorem op_endpoints (data : SpectralSequenceDataCore I c r₀)
    (r : ℤ) (hr : r₀ ≤ r) (pq : K) :
    (data.op.i₀ r pq hr, data.op.i₁ pq, data.op.i₂ pq, data.op.i₃ r pq hr) =
      (data.i₃ r pq hr, data.i₂ pq, data.i₁ pq, data.i₀ r pq hr) := rfl

end CategoryTheory.Abelian.SpectralObject.SpectralSequenceDataCore
