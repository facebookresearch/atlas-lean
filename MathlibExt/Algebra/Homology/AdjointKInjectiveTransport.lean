/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.AdditiveCochainAdjunction
public import MathlibExt.Algebra.Homology.NativeCoefficientHomology
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Earned K-injective transport through an exact left adjoint

Let L : D→C be exact and additive and F : C→D its additive right adjoint.
The original left coefficient image of an acyclic complex is acyclic.
Transpose a map into F(J) through the actual cochain adjunction, use the
native K-injective null homotopy in J, and map and precompose that homotopy
through the original right functor and unit. The actual triangle factor
recovers the original map. This earns K-injectivity of F(J).

Native injective transport also earns injectivity of the coefficient degrees.
These statements do not assert that F preserves arbitrary quasi-isomorphisms
and do not assume that its cochain image is a desired model.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.AdjointKInjectiveTransport

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {L : D ⥤ C} {F : C ⥤ D} [L.Additive] [F.Additive]
  (adj : L ⊣ F) [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- Actual exact coefficients send the original acyclic complex to an
acyclic complex through native mapped homology. -/
theorem left_map_acyclic (K : CochainComplex D ℤ) (hK : K.Acyclic) :
    ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic := by
  intro i
  apply (exactAt_iff_isZero_homology _ i).mpr
  exact (Iso.isZero_iff (NativeCoefficientHomology.iso L K i)).mp
    (L.map_isZero ((exactAt_iff_isZero_homology K i).mp (hK i)))

/-- The original native cochain adjunction factor recovers the original
map after transposition. -/
theorem transpose_factor {K : CochainComplex D ℤ} {J : CochainComplex C ℤ}
    (f : K ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J) :
    (AdditiveAdjunction.onComplexes adj (ComplexShape.up ℤ)).unit.app K ≫
        (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (((AdditiveAdjunction.onComplexes adj (ComplexShape.up ℤ)).homEquiv K J).symm f) = f := by
  rw [← Adjunction.homEquiv_unit]
  exact Equiv.apply_symm_apply _ f

/-- The null homotopy is built by native transposition, mapping and the
original actual unit. No image K-injectivity is supplied as a hypothesis. -/
def mappedNullHomotopy {K : CochainComplex D ℤ} {J : CochainComplex C ℤ} [J.IsKInjective]
    (f : K ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J) (hK : K.Acyclic) :
    Homotopy f 0 := by
  let a := AdditiveAdjunction.onComplexes adj (ComplexShape.up ℤ)
  let g := (a.homEquiv K J).symm f
  let h := F.mapHomotopy (IsKInjective.homotopyZero g (left_map_acyclic (L := L) K hK))
  exact (Homotopy.ofEq (transpose_factor adj f).symm).trans
    ((h.compLeft (a.unit.app K)).trans (Homotopy.ofEq (by
      simp only [Functor.map_zero, CategoryTheory.Limits.comp_zero])))

theorem map_isKInjective (J : CochainComplex C ℤ) [J.IsKInjective] :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).IsKInjective where
  nonempty_homotopy_zero f hK := ⟨mappedNullHomotopy adj f hK⟩

/-- Native ordinary injective transport applies to each exact left-adjoint
degree, independently of a choice of complex resolution. -/
theorem map_degree_injective (J : CochainComplex C ℤ) [∀ i : ℤ, Injective (J.X i)] (i : ℤ) :
    Injective (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).X i) :=
  adj.map_injective (J.X i) inferInstance

end CochainComplex.AdjointKInjectiveTransport
