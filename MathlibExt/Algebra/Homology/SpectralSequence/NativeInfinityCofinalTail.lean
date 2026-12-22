/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.NativeInfinityMaps

/-! # Finite deletion from the original native cycle and boundary towers -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SpectralSequence

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
  [HasCoproducts.{v} C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- The original native cycle intersection after deleting finitely many stages. -/
def nativeInfinityTailCycles (E : SpectralSequence C c r₀) (pq : κ) (n : ℕ) :
    Subobject ((E.page (r₀ + (0 : ℕ)) (by omega)).X pq) :=
  ⨅ k, nativeCycles E pq (n + k)

/-- The original native boundary union after deleting finitely many stages. -/
def nativeInfinityTailBoundaries (E : SpectralSequence C c r₀) (pq : κ) (n : ℕ) :
    Subobject ((E.page (r₀ + (0 : ℕ)) (by omega)).X pq) :=
  ⨆ k, nativeBoundaries E pq (n + k)

/-- The decreasing original cycle tower has the same intersection on every finite tail. -/
theorem nativeInfinityTailCycles_eq (E : SpectralSequence C c r₀) (pq : κ) (n : ℕ) :
    nativeInfinityTailCycles E pq n = nativeInfinityCycles E pq := by
  apply le_antisymm
  · apply le_iInf
    intro j
    exact (iInf_le (fun k => nativeCycles E pq (n + k)) j).trans
      (nativeCycles_antitone E pq (Nat.le_add_left j n))
  · apply le_iInf
    intro k
    exact iInf_le (nativeCycles E pq) (n + k)

/-- The increasing original boundary tower has the same union on every finite tail. -/
theorem nativeInfinityTailBoundaries_eq (E : SpectralSequence C c r₀) (pq : κ) (n : ℕ) :
    nativeInfinityTailBoundaries E pq n = nativeInfinityBoundaries E pq := by
  apply le_antisymm
  · apply iSup_le
    intro k
    exact le_iSup (nativeBoundaries E pq) (n + k)
  · apply iSup_le
    intro j
    exact (nativeBoundaries_monotone E pq (Nat.le_add_left j n)).trans
      (le_iSup (fun k => nativeBoundaries E pq (n + k)) j)

theorem nativeInfinityTailBoundaries_le_cycles
    (E : SpectralSequence C c r₀) (pq : κ) (n : ℕ) :
    nativeInfinityTailBoundaries E pq n ≤ nativeInfinityTailCycles E pq n := by
  rw [nativeInfinityTailBoundaries_eq, nativeInfinityTailCycles_eq]
  exact nativeInfinityBoundaries_le_cycles E pq

/-- The genuine infinity quotient may be formed from any finite tail of the
original native stages, in the same original initial-page object. -/
def nativeInfinityTailPage (E : SpectralSequence C c r₀) (pq : κ) (n : ℕ) : C :=
  cokernel (Subobject.ofLE _ _ (nativeInfinityTailBoundaries_le_cycles E pq n))

/-- Finite deletion of the original cycle/boundary towers leaves the genuine
native infinity quotient unchanged. -/
def nativeInfinityCofinalTailIso (E : SpectralSequence C c r₀) (pq : κ) (n : ℕ) :
    nativeInfinityPage E pq ≅ nativeInfinityTailPage E pq n :=
  eqToIso (by
    unfold nativeInfinityTailPage
    rw [nativeInfinityTailBoundaries_eq, nativeInfinityTailCycles_eq]
    rfl)

end CategoryTheory.SpectralSequence
