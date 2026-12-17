/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactVanishing

/-!
# Zero families and dimension zero for ordinary right-derived functors

A zero additive functor sends every term of an injective resolution to a zero
object, so its whole right-derived family vanishes. For a left exact functor the
degree-zero unit reflects this zero condition. An exact functor therefore has
cohomological dimension zero precisely when it is nonzero.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- Every ordinary right-derived object of a zero additive functor is zero,
including degree zero. -/
theorem rightDerived_isZeroFamily_of_isZero (hF : IsZero F) :
    FunctorFamily.IsZeroFamily F.rightDerived := by
  intro n X
  let I := injectiveResolution X
  let K := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  have hK : K.ExactAt n :=
    ShortComplex.exact_of_isZero_X₂ (K.sc n) (hF.obj (I.cocomplex.X n))
  exact (I.isoRightDerivedObj F n).isZero_iff.mpr hK.isZero_homology

/-- For an additive left exact functor, the whole ordinary right-derived family
is zero if and only if the coefficient functor is zero. -/
theorem rightDerived_isZeroFamily_iff_of_preservesFiniteLimits [PreservesFiniteLimits F] :
    FunctorFamily.IsZeroFamily F.rightDerived ↔ IsZero F := by
  constructor
  · intro h
    have h0 : IsZero (F.rightDerived 0) := (F.rightDerived 0).isZero_iff.mpr (h 0)
    exact F.rightDerivedZeroIsoSelf.isZero_iff.mp h0
  · exact rightDerived_isZeroFamily_of_isZero F

/-- An exact additive functor with enough injectives in its source has
cohomological dimension zero exactly when it is a nonzero functor. -/
theorem rightDerived_hasDimension_zero_iff_of_exact [EnoughInjectives C]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    FunctorFamily.HasDimension F.rightDerived 0 ↔ ¬ IsZero F := by
  constructor
  · intro hd hF
    exact (rightDerived_isZeroFamily_of_isZero F hF).not_hasDimension 0 hd
  · intro hF
    refine ⟨F.rightDerived_vanishesAbove_zero_of_exact, ?_⟩
    rw [FunctorFamily.mem_support_iff_not_isZero]
    intro h0
    exact hF (F.rightDerivedZeroIsoSelf.isZero_iff.mp h0)

end CategoryTheory.Functor
