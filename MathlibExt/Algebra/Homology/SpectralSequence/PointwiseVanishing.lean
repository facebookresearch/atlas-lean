/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic

/-!
# Pointwise vanishing on every later native page

A zero object at one actual page position stays zero at the same
position on every later page. Only the native successor homology
isomorphisms are used; page shapes and index universes are arbitrary.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.SpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type w} {c : ℤ → ComplexShape I} {r₀ : ℤ}
  (S : SpectralSequence C c r₀)

/-- A zero actual page position remains zero at every later native page,
for arbitrary page shapes and without a global support hypothesis. -/
theorem isZero_page_X_of_isZero_earlierPage_X (s : ℤ) (hs : r₀ ≤ s)
    (r : ℤ) (hsr : s ≤ r) (i : I) (hz : IsZero ((S.page s hs).X i)) :
    IsZero ((S.page r (hs.trans hsr)).X i) := by
  have h : ∀ n : ℕ, IsZero ((S.page (s + (n : ℤ)) (by omega)).X i) := by
    intro n
    induction n with
    | zero =>
      exact hz.of_iso (S.pageXIsoOfEq i (s + ((0 : ℕ) : ℤ)) s (by omega) (by omega))
    | succ n ih =>
      have hh : IsZero ((S.page (s + (n : ℤ)) (by omega)).homology i) :=
        ShortComplex.isZero_homology_of_isZero_X₂ _ ih
      exact hh.of_iso
        (S.iso (s + (n : ℤ)) (s + ((n + 1 : ℕ) : ℤ)) i (by omega) (by omega)).symm
  have heq : s + ((r - s).toNat : ℤ) = r := by omega
  exact (h (r - s).toNat).of_iso
    (S.pageXIsoOfEq i r (s + ((r - s).toNat : ℤ)) heq.symm (hs.trans hsr))

/-- Every later differential out of an initially zero position is zero. -/
theorem page_d_eq_zero_of_isZero_earlierPage_X (s : ℤ) (hs : r₀ ≤ s)
    (r : ℤ) (hsr : s ≤ r) (i j : I) (hz : IsZero ((S.page s hs).X i)) :
    (S.page r (hs.trans hsr)).d i j = 0 :=
  (S.isZero_page_X_of_isZero_earlierPage_X s hs r hsr i hz).eq_of_src _ _

end CategoryTheory.SpectralSequence
