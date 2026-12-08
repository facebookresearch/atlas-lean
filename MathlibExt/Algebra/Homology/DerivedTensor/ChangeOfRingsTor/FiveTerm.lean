/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.ConvergenceAndEdges
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.Exactness
public import Mathlib.Algebra.Homology.ExactSequence

/-!
# The genuine change-of-rings Tor five-term sequence

The four displayed maps are transported from the same native first-quadrant five-term
sequence. Its exactness is preserved by the earned E₂ and ordinary R-Tor isomorphisms.
For the regular S coefficient, the actual unit-tensor comparison identifies the coefficient
functor with exact restriction. Positive outer derived values therefore vanish, and the
vertical degree-one edge is an isomorphism. This remains valid when S is nonflat over R.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.ComposableArrows HomologicalComplex₂

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The change-of-rings five-term sequence, with its actual d₂ and ordinary R-Tor edges. -/
def fiveTerm (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R) :
    ComposableArrows (ModuleCat.{u} R) 4 :=
  mk₄ (edgeTwo f N M) (transgression f N M) (edgeOneIn f N M) (edgeOneOut f N M)

/-- The native five-term sequence is isomorphic to the displayed Tor sequence, with
no desired exactness or edge compatibility supplied as input. -/
def nativeFiveTermIso (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R) :
    (coefficientBicomplex f N M).partialTotalFiveTerm ≅ fiveTerm f N M :=
  isoMk₄ (endpointTorIso f N M 2) (secondPageDerivedIso f N M 2 0)
    (secondPageDerivedIso f N M 0 1) (endpointTorIso f N M 1)
    (secondPageDerivedIso f N M 1 0)
    (by simp only [fiveTerm, edgeTwo, Category.assoc, Iso.hom_inv_id_assoc])
    (by simp only [fiveTerm, transgression, Category.assoc, Iso.hom_inv_id_assoc])
    (by simp only [fiveTerm, edgeOneIn, Category.assoc, Iso.hom_inv_id_assoc])
    (by simp only [fiveTerm, edgeOneOut, Category.assoc, Iso.hom_inv_id_assoc])

/-- Actual five-term exactness follows from the existing native image-quotient proof. -/
theorem fiveTerm_exact (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R) :
    (fiveTerm f N M).Exact :=
  ComposableArrows.exact_of_iso (nativeFiveTermIso f N M)
    (coefficientBicomplex f N M).partialTotalFiveTerm_exact

/-- Vanishing of the two horizontal-axis outer Tor objects makes the actual vertical
edge an isomorphism, by the two neighboring exact windows of this same sequence. -/
theorem edgeOneIn_isIso_of_horizontal_vanishing (f : R →+* S)
    (N : ModuleCat.{u} S) (M : ModuleCat.{u} R)
    (h₂ : IsZero ((outerCoefficientTor f N 2).obj ((innerScalarTor f 0).obj M)))
    (h₁ : IsZero ((outerCoefficientTor f N 1).obj ((innerScalarTor f 0).obj M))) :
    IsIso (edgeOneIn f N M) := by
  have h := fiveTerm_exact f N M
  letI : Mono (edgeOneIn f N M) := (h.exact 1).mono_g (h₂.eq_of_src _ _)
  letI : Epi (edgeOneIn f N M) := (h.exact 2).epi_f (h₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- Positive outer Tor vanishes for the regular S coefficient by actual unit-tensor
cancellation and exact restriction, without requiring S flat over R. -/
theorem outerUnitTor_isZero (f : R →+* S) (X : ModuleCat.{u} S) (n : ℕ) :
    IsZero ((outerCoefficientTor f (𝟙_ (ModuleCat.{u} S)) (n + 1)).obj X) := by
  letI := BaseChange.restrictModules_preservesHomology.{u, u, 0} f
  have hz := (ModuleCat.restrictScalars f).isZero_leftDerived_obj_succ_of_preservesHomology X n
  exact hz.of_iso ((NatIso.leftDerived (coefficientUnitIso f) (n + 1)).app X)

/-- The actual vertical degree-one edge is an isomorphism for the regular S coefficient.
The result is earned by exactness and the unit's two horizontal outer-Tor vanishings. -/
def regularCoefficientTorOneEdgeIso (f : R →+* S) (M : ModuleCat.{u} R) :
    (outerCoefficientTor f (𝟙_ (ModuleCat.{u} S)) 0).obj ((innerScalarTor f 1).obj M) ≅
      abutment f (𝟙_ (ModuleCat.{u} S)) M 1 := by
  letI := edgeOneIn_isIso_of_horizontal_vanishing f (𝟙_ (ModuleCat.{u} S)) M
    (outerUnitTor_isZero f ((innerScalarTor f 0).obj M) 1)
    (outerUnitTor_isZero f ((innerScalarTor f 0).obj M) 0)
  exact asIso (edgeOneIn f (𝟙_ (ModuleCat.{u} S)) M)

end ModuleCat.DerivedTensor.ChangeOfRingsTor
