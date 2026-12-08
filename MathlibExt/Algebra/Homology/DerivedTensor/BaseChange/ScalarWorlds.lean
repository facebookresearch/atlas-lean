/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.BaseChange.DerivedProjection
public import Mathlib.Algebra.Ring.ULift

/-!
# Independent original scalar and coefficient universes

For R:Type u, S:Type v and coefficient world w, both scalar rings are lifted to the common
world max(u,v,w). Native RingHom.ulift retains the original scalar map. Restriction along
the native ring equivalences gives exact scalar views between original modules in the common
carrier world and modules over the lifted scalar rings. Native equivalence preservation earns
projectivity of the lifted complex.

This permits the existing full-derived fixed tensor APIs to operate in one common native
monoidal world while keeping the original independent worlds explicit. The original target
coefficient functor is obtained by exact restriction into and out of that scalar world.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u v w

namespace ModuleCat.DerivedTensor.BaseChange

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- Source scalars lifted into the actual common ring/coefficient carrier world. -/
abbrev LiftedSource := ULift.{max v w} R

/-- Target scalars lifted into the same common carrier world. -/
abbrev LiftedTarget := ULift.{max u w} S

/-- The native lifted scalar homomorphism retains the original f on down coordinates. -/
abbrev commonScalarHom (f : R →+* S) : LiftedSource.{u, v, w} (R := R) →+*
    LiftedTarget.{u, v, w} (S := S) := f.ulift

/-- An actual original projective complex is viewed over the lifted source scalar ring
by native exact restriction along its ring equivalence. -/
abbrev sourceLiftComplexFunctor :
    CochainComplex (ModuleCat.{max u v w} R) ℤ ⥤
      Complex (LiftedSource.{u, v, w} (R := R)) :=
  (ModuleCat.restrictScalars
    (ULift.ringEquiv : LiftedSource.{u, v, w} (R := R) ≃+* R).toRingHom).
      mapHomologicalComplex (ComplexShape.up ℤ)

/-- Native ring-equivalence restriction earns projectivity of every lifted original term. -/
theorem sourceLift_term_projective (P : CochainComplex (ModuleCat.{max u v w} R) ℤ)
    [∀ i : ℤ, Projective (P.X i)] (i : ℤ) :
    Projective (((sourceLiftComplexFunctor.{u, v, w} (R := R)).obj P).X i) := by
  change Projective ((ModuleCat.restrictScalars
    (ULift.ringEquiv : LiftedSource.{u, v, w} (R := R) ≃+* R).toRingHom).obj (P.X i))
  infer_instance

/-- The original actual upper support bound is retained under the exact scalar view. -/
theorem sourceLift_isStrictlyLE (P : CochainComplex (ModuleCat.{max u v w} R) ℤ)
    (d : ℤ) [P.IsStrictlyLE d] :
    ((sourceLiftComplexFunctor.{u, v, w} (R := R)).obj P).IsStrictlyLE d := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  exact (ModuleCat.restrictScalars
    (ULift.ringEquiv : LiftedSource.{u, v, w} (R := R) ≃+* R).toRingHom).
      map_isZero (P.isZero_of_isStrictlyLE d i hi)

variable [HasDerivedCategory (ModuleCat.{max u v w} (LiftedSource.{u, v, w} (R := R)))]
  [HasDerivedCategory (ModuleCat.{max u v w} (LiftedTarget.{u, v, w} (S := S)))]

/-- Generic original projective data give the genuine base-changed full tensor functor in
the common scalar world, with no target-ring flatness or desired output property supplied. -/
def liftedBaseChangedTensor (f : R →+* S)
    (P : CochainComplex (ModuleCat.{max u v w} R) ℤ) (d : ℤ)
    [P.IsStrictlyLE d] [∀ i : ℤ, Projective (P.X i)] :
    DerivedCategory (ModuleCat.{max u v w} (LiftedTarget.{u, v, w} (S := S))) ⥤
      DerivedCategory (ModuleCat.{max u v w} (LiftedTarget.{u, v, w} (S := S))) := by
  letI := sourceLift_isStrictlyLE.{u, v, w} P d
  letI : ∀ i : ℤ, Projective
      (((sourceLiftComplexFunctor.{u, v, w} (R := R)).obj P).X i) :=
    fun i => sourceLift_term_projective.{u, v, w} P i
  exact baseChangedTensor (commonScalarHom.{u, v, w} f)
    ((sourceLiftComplexFunctor.{u, v, w} (R := R)).obj P) d

/-- The original fixed-projective tensor functor in the common native scalar world. -/
def liftedOriginalFixedTensor
    (P : CochainComplex (ModuleCat.{max u v w} R) ℤ) (d : ℤ)
    [P.IsStrictlyLE d] [∀ i : ℤ, Projective (P.X i)] :
    DerivedCategory (ModuleCat.{max u v w} (LiftedSource.{u, v, w} (R := R))) ⥤
      DerivedCategory (ModuleCat.{max u v w} (LiftedSource.{u, v, w} (R := R))) := by
  letI := sourceLift_isStrictlyLE.{u, v, w} P d
  letI : ∀ i : ℤ, Projective
      (((sourceLiftComplexFunctor.{u, v, w} (R := R)).obj P).X i) :=
    fun i => sourceLift_term_projective.{u, v, w} P i
  exact boundedProjectiveLocalizedTensor
    ((sourceLiftComplexFunctor.{u, v, w} (R := R)).obj P) d

/-- The generic actual scalar view carries the full coefficient projection formula, with
all independent original scalar and coefficient worlds retained by native lift maps. -/
def liftedDerivedProjectionFormula (f : R →+* S)
    (P : CochainComplex (ModuleCat.{max u v w} R) ℤ) (d : ℤ)
    [P.IsStrictlyLE d] [∀ i : ℤ, Projective (P.X i)] :
    liftedBaseChangedTensor.{u, v, w} f P d ⋙
        derivedRestriction (commonScalarHom.{u, v, w} f) ≅
      derivedRestriction (commonScalarHom.{u, v, w} f) ⋙
        liftedOriginalFixedTensor.{u, v, w} P d := by
  letI := sourceLift_isStrictlyLE.{u, v, w} P d
  letI : ∀ i : ℤ, Projective
      (((sourceLiftComplexFunctor.{u, v, w} (R := R)).obj P).X i) :=
    fun i => sourceLift_term_projective.{u, v, w} P i
  exact derivedProjectionFormula (commonScalarHom.{u, v, w} f)
    ((sourceLiftComplexFunctor.{u, v, w} (R := R)).obj P) d

end ModuleCat.DerivedTensor.BaseChange
