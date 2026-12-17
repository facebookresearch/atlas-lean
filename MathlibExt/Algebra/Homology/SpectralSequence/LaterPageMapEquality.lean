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

Let `α β : S ⟶ T` be morphisms of spectral sequences in an abelian category.
Each integer `r ≥ r₀` selects a page, a homological complex of shape `c r`.
On that page, `i : ι` indexes an object of the complex.

If the maps agree on page `N ≥ r₀`, they agree on page `N + 1` and hence on every
page `r ≥ N`. Applying `HomologicalComplex.congr_hom` at `i` gives equality of the
corresponding components on that page.
-/

@[expose] public section

universe u v t

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type t} {c : ℤ → ComplexShape ι} {r₀ : ℤ}
  {S T : SpectralSequence C c r₀}

/-- Let `S` and `T` be spectral sequences in an abelian category starting on page `r₀`.
If two morphisms `S ⟶ T` agree on page `r ≥ r₀`, they agree on page `r + 1`. -/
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
