/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.LaterPageMapEquality

/-!
# Starting a native spectral sequence at a later page
Graph: new
Place: CategoryTheory/homological-algebra/complexes-and-homology

Restrict the pages and the native successor homology isomorphisms to a
later starting page. A morphism of the restricted sequences is determined
by its map on that first retained page.
-/

@[expose] public noncomputable section

universe u v w

open CategoryTheory

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ℤ → ComplexShape ι} {r₀ : ℤ}

/-- Retain the actual pages and homology transitions starting at `N`. -/
def fromPage (S : SpectralSequence C c r₀) (N : ℤ) (h : r₀ ≤ N) :
    SpectralSequence C c N where
  page r hr := S.page r (h.trans hr)
  iso r r' pq hrr' hr := S.iso r r' pq hrr' (h.trans hr)

/-- A native sequence map restricts to the same maps on the retained pages. -/
def fromPageMap {S T : SpectralSequence C c r₀} (φ : S ⟶ T) (N : ℤ) (h : r₀ ≤ N) :
    fromPage S N h ⟶ fromPage T N h where
  hom r hr := φ.hom r (h.trans hr)
  comm r r' pq hrr' hr := φ.comm r r' pq hrr' (h.trans hr)

@[simp]
lemma fromPageMap_hom {S T : SpectralSequence C c r₀} (φ : S ⟶ T)
    (N : ℤ) (h : r₀ ≤ N) (r : ℤ) (hr : N ≤ r) :
    (fromPageMap φ N h).hom r hr = φ.hom r (h.trans hr) := rfl

/-- A map is determined by its first retained page through the native homology transitions. -/
lemma hom_ext_of_start {S T : SpectralSequence C c r₀} {φ ψ : S ⟶ T}
    (h : φ.hom r₀ (le_refl r₀) = ψ.hom r₀ (le_refl r₀)) : φ = ψ := by
  apply hom_ext
  intro r hr
  exact Hom.hom_eq_at_later_page h hr

end CategoryTheory.SpectralSequence
