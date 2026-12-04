/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic

/-!
# Equality of spectral-sequence maps on later pages

Let `α β : S ⟶ T` be morphisms of spectral sequences in an abelian category, with
arbitrary page shapes and starting page `r₀`. Equality `α.hom N hN = β.hom N hN` at
`r₀ ≤ N` passes to its successor and every page `r` with `N ≤ r`. Native
`HomologicalComplex.congr_hom` then gives equality on every component. Object,
morphism and page-index universes remain independent.
-/

@[expose] public section

open CategoryTheory

universe u v t

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type t} {c : ℤ → ComplexShape ι} {r₀ : ℤ}
  {S T : SpectralSequence C c r₀}

/-- For spectral-sequence maps in an abelian category, equality at a page `r ≥ r₀`
passes to the successor page `r + 1` through the native homology comparisons. -/
theorem Hom.hom_eq_successor_of_hom_eq {α β : S ⟶ T} {r : ℤ} {hr : r₀ ≤ r}
    (h : α.hom r hr = β.hom r hr) :
    α.hom (r + 1) (by omega) = β.hom (r + 1) (by omega) := by
  apply HomologicalComplex.hom_ext
  intro i
  apply (cancel_epi ((S.iso r (r + 1) i rfl hr).hom)).mp
  calc
    _ = HomologicalComplex.homologyMap (α.hom r hr) i ≫
        (T.iso r (r + 1) i rfl hr).hom := (α.comm r (r + 1) i rfl hr).symm
    _ = HomologicalComplex.homologyMap (β.hom r hr) i ≫
        (T.iso r (r + 1) i rfl hr).hom := by rw [h]
    _ = _ := β.comm r (r + 1) i rfl hr

/-- For spectral-sequence maps in an abelian category and `r₀ ≤ N ≤ r`, equality
`α.hom N hN = β.hom N hN` determines equality of the maps at the later page `r`. -/
theorem Hom.hom_eq_at_later_page {α β : S ⟶ T} {N : ℤ} {hN : r₀ ≤ N}
    (h : α.hom N hN = β.hom N hN) {r : ℤ} (hNr : N ≤ r) :
    α.hom r (by omega) = β.hom r (by omega) := by
  induction r, hNr using Int.leInduction with
  | base => exact h
  | succ r hNr ih =>
      exact Hom.hom_eq_successor_of_hom_eq ih

end CategoryTheory.SpectralSequence
