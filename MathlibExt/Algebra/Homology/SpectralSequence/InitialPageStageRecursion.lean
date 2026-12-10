/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.InitialPageTower

/-!
# Uniqueness of the initial-page cycle recursion

An initial-page stage advances by pulling back the actual cycles inclusion
along its projection to the current page. Its projection to the next page
is the original homology projection followed by the spectral-sequence iso.
The identity stage and this successor determine the entire stage family.
The result applies to arbitrary page shapes and starting indices.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uI

namespace CategoryTheory.SpectralSequence

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {κ : Type uI} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

namespace InitialPageStage

variable {E : SpectralSequence C c r₀} {i : κ} {k : ℕ}

/-- Advance one stage using the actual pullback of the current page cycles. -/
def succ (s : InitialPageStage E i k) : InitialPageStage E i (k + 1) where
  obj := pullback s.proj ((E.page (r₀ + k) (by omega)).iCycles i)
  incl := pullback.fst _ _ ≫ s.incl
  mono_incl := by
    letI : Mono s.incl := s.mono_incl
    infer_instance
  proj := pullback.snd _ _ ≫ (E.page (r₀ + k) (by omega)).homologyπ i ≫
    (E.iso (r₀ + k) (r₀ + ((k + 1 : ℕ) : ℤ)) i (by omega) (by omega)).hom

end InitialPageStage

/-- The native recursive family uses this same literal stage successor. -/
@[simp]
theorem initialPageStage_succ (E : SpectralSequence C c r₀) (i : κ) (k : ℕ) :
    initialPageStage E i (k + 1) = (initialPageStage E i k).succ := rfl

/-- A stage family with the same identity stage and actual cycles-pullback
successor agrees with the native family at every finite page offset. -/
theorem initialPageStage_unique (E : SpectralSequence C c r₀) (i : κ)
    (stage : ∀ k : ℕ, InitialPageStage E i k)
    (hzero : stage 0 = initialPageStage E i 0)
    (hsucc : ∀ k : ℕ, stage (k + 1) = (stage k).succ) :
    ∀ k : ℕ, stage k = initialPageStage E i k := by
  intro k
  induction k with
  | zero => exact hzero
  | succ k ih =>
      rw [hsucc k, ih]
      rfl

end CategoryTheory.SpectralSequence
