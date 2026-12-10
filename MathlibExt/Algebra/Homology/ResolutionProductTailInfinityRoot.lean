/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailHomologyFiltration
public import MathlibExt.Algebra.Homology.SpectralSequence.InitialPageRootNonvanishing

/-!
# Actual finite quotient roots in the native product-tail infinity object

A common nonzero cohomology class in the original first quotient that lies
in every original finite-quotient transition image gives a root in every
native finite cycle stage. The actual physical stage/image comparison and
the native image factorization construct those stage lifts. With all
actual incoming maps zero, the same root survives in the genuine native
infinity quotient. No compatible inverse-limit cohomology lift is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u

namespace HomologicalComplex₂

variable (K : HomologicalComplex₂ Ab.{u}ᵒᵖ (.down ℤ) (.down ℤ))
  [K.HasTotal (.down ℤ)]

/-- An actual common first-quotient root in every finite transition
image lifts to every native cycle stage through the original physical
image comparison. The stage lift is constructed from the native image. -/
theorem dualResolutionInitialPageStage_root_of_finite_quotient_root
    (p q : ℤ)
    (z : (cokernel (K.dualResolutionTailMap p (p + 1) (by omega))).homology (p + q))
    (k : ℕ)
    (u : (K.dualResolutionFiniteTailQuotient p (1 + (k : ℤ)) (by omega)).homology (p + q))
    (hu : homologyMap (K.dualResolutionFiniteQuotientToFirstLayer p (1 + (k : ℤ)) (by omega))
      (p + q) u = z) :
    ∃ x : (SpectralSequence.initialPageStage K.dualResolutionTailSpectralSequence (p, q) k).obj,
      (SpectralSequence.initialPageStage K.dualResolutionTailSpectralSequence (p, q) k).incl x =
        (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q).inv z := by
  let e := K.dualResolutionTailSpectralSequenceE1PhysicalIso p q
  let s := SpectralSequence.initialPageStage K.dualResolutionTailSpectralSequence (p, q) k
  let f := homologyMap (K.dualResolutionFiniteQuotientToFirstLayer p (1 + (k : ℤ)) (by omega)) (p + q)
  let m := s.incl ≫ e.hom
  letI := s.mono_incl
  have heq : Subobject.mk m = Subobject.mk (image.ι f) :=
    K.dualResolutionInitialCycleStage_physical_image p q k
  let a : image f ⟶ s.obj := Subobject.ofMkLEMk (image.ι f) m heq.ge
  have ha : a ≫ m = image.ι f := Subobject.ofMkLEMk_comp heq.ge
  refine ⟨a (factorThruImage f u), ?_⟩
  apply (AddCommGrpCat.mono_iff_injective e.hom).mp inferInstance
  calc
    e.hom (s.incl (a (factorThruImage f u))) = m (a (factorThruImage f u)) := rfl
    _ = image.ι f (factorThruImage f u) := ConcreteCategory.congr_hom ha _
    _ = f u := ConcreteCategory.congr_hom (image.fac f) u
    _ = z := hu
    _ = e.hom (e.inv z) := by
      simpa only [ConcreteCategory.comp_apply] using
        (ConcreteCategory.congr_hom e.inv_hom_id z).symm

/-- The actual original native infinity quotient is nonzero when a
common nonzero first-quotient class has all actual finite quotient lifts
and every actual incoming page map vanishes. No weak-convergence or
infinity isomorphism is supplied as a premise. -/
theorem dualResolutionInitialPageInfinity_not_isZero_of_finite_quotient_root
    (p q : ℤ)
    (z : (cokernel (K.dualResolutionTailMap p (p + 1) (by omega))).homology (p + q))
    (hz : z ≠ 0)
    (hlift : ∀ k : ℕ, ∃ u :
      (K.dualResolutionFiniteTailQuotient p (1 + (k : ℤ)) (by omega)).homology (p + q),
      homologyMap (K.dualResolutionFiniteQuotientToFirstLayer p (1 + (k : ℤ)) (by omega))
        (p + q) u = z)
    (hin : ∀ k : ℕ,
      (((K.dualResolutionTailSpectralSequence).page (1 + (k : ℤ)) (by omega)).sc (p, q)).f = 0) :
    ¬ IsZero (SpectralSequence.initialPageInfinity K.dualResolutionTailSpectralSequence (p, q)) := by
  let e := K.dualResolutionTailSpectralSequenceE1PhysicalIso p q
  have hx : e.inv z ≠ 0 := by
    intro h
    have h' : e.inv z = e.inv 0 := by simpa only [map_zero] using h
    exact hz (((AddCommGrpCat.mono_iff_injective e.inv).mp inferInstance) h')
  apply SpectralSequence.initialPageInfinity_not_isZero_of_common_stage_root
    K.dualResolutionTailSpectralSequence (p, q) (e.inv z) hx ?_ hin
  intro k
  obtain ⟨u, hu⟩ := hlift k
  exact K.dualResolutionInitialPageStage_root_of_finite_quotient_root p q z k u hu

end HomologicalComplex₂
