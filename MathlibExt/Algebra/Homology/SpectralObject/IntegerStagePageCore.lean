/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import Mathlib.Algebra.Homology.SpectralObject.FirstPage
public import Mathlib.Algebra.Homology.SpectralObject.SpectralSequence
import Mathlib.Tactic

/-! # Relative pages along an arbitrary increasing integer family of stages -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.ComposableArrows

namespace CategoryTheory.Abelian.SpectralObject

variable {ι : Type*} [Preorder ι]

/-- An increasing integer family of stages gives relative pages of shape `(r,1-r)`,
starting with the middle interval on the first page. -/
@[simps!]
def integerStagePageCore (f : ℤ →o ι) :
    SpectralSequenceDataCore ι
      (fun r => ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 1 where
  deg pq := pq.1 + pq.2
  i₀ r pq _ := f (-pq.1 - r)
  i₁ pq := f (-pq.1 - 1)
  i₂ pq := f (-pq.1)
  i₃ r pq _ := f (-pq.1 + r - 1)
  le₀₁ r pq hr := f.monotone (by omega)
  le₁₂ pq := f.monotone (by omega)
  le₂₃ r pq hr := f.monotone (by omega)
  hc := by rintro r pq _ rfl _; dsimp; omega
  hc₀₂ := by rintro r pq _ rfl _; congr 1; dsimp; omega
  hc₁₃ := by rintro r pq _ rfl _; congr 1; dsimp; omega
  antitone_i₀ r r' pq hr hrr' := f.monotone (by omega)
  monotone_i₃ r r' pq hr hrr' := f.monotone (by omega)
  i₀_prev := by rintro r r' pq _ rfl hrr' _; congr 1; dsimp; omega
  i₃_next := by rintro r r' pq _ rfl hrr' _; congr 1; dsimp; omega

instance (f : ℤ →o ι) : (integerStagePageCore f).HasFirstPageComputation where
  hi₀₁ pq := by simp [integerStagePageCore]
  hi₂₃ pq := by simp [integerStagePageCore]

variable {C : Type*} [Category* C] [Abelian C]

/-- The full integer shape has a predecessor and successor at every position,
so the native spectral-sequence condition holds for every spectral object. -/
instance (X : SpectralObject C ι) (f : ℤ →o ι) :
    X.HasSpectralSequence (integerStagePageCore f) where
  isZero_H_obj_mk₁_i₀_le r r' pq hpq n hn hrr' hr := by
    exfalso
    exact hpq _ rfl
  isZero_H_obj_mk₁_i₃_le r r' pq hpq n hn hrr' hr := by
    exfalso
    exact hpq (pq - (r, 1 - r)) (by simp)

end CategoryTheory.Abelian.SpectralObject
