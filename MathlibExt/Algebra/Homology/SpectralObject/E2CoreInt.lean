/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Homology.SpectralObject.FirstPage
public import Lean.Elab.Tactic.Omega

/-!
# The finite-integer recipe for an E₂ cohomological spectral sequence

This is the integer-indexed version of the native `coreE₂Cohomological`
recipe. The index calculations adapt its proofs by Joël Riou. All page
positions use finite indices, so no infinite endpoint is required.
-/

@[expose] public section

namespace CategoryTheory.Abelian.SpectralObject

open Category Limits

/-- The page `r` uses the interval indices
`q-r+2 ≤ q ≤ q+1 ≤ q+r-1`, in cohomological degree `p+q`. -/
def coreE₂CohomologicalInt :
    SpectralSequenceDataCore ℤ (fun r ↦ ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 2 where
  deg pq := pq.1 + pq.2
  i₀ r pq _ := pq.2 - r + 2
  i₁ pq := pq.2
  i₂ pq := pq.2 + 1
  i₃ r pq _ := pq.2 + r - 1
  le₀₁ r pq hr := by omega
  le₁₂ pq := by omega
  le₂₃ r pq hr := by omega
  hc := by rintro r pq _ rfl _; dsimp; omega
  hc₀₂ := by rintro r pq _ rfl _; dsimp; omega
  hc₁₃ := by rintro r pq _ rfl _; dsimp; omega
  antitone_i₀ r r' pq hr hrr' := by omega
  monotone_i₃ r r' pq hr hrr' := by omega
  i₀_prev := by rintro r r' pq _ rfl hrr' hr; dsimp; omega
  i₃_next := by rintro r r' pq _ rfl hrr' hr; dsimp; omega

instance : coreE₂CohomologicalInt.HasFirstPageComputation where
  hi₀₁ pq := by dsimp [coreE₂CohomologicalInt]; omega
  hi₂₃ pq := by dsimp [coreE₂CohomologicalInt]; omega

instance {C : Type*} [Category* C] [Abelian C] (X : SpectralObject C ℤ) :
    X.HasSpectralSequence coreE₂CohomologicalInt where
  isZero_H_obj_mk₁_i₀_le r r' pq hpq n hn hrr' hr := by
    exfalso
    exact hpq _ rfl
  isZero_H_obj_mk₁_i₃_le r r' pq hpq n hn hrr' hr := by
    exfalso
    exact hpq (pq - (r, 1 - r)) (by simp)

end CategoryTheory.Abelian.SpectralObject
