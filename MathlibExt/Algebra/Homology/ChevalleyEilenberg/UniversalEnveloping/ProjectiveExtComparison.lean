/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ExtComparison
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveResolution

/-!
# Exterior cohomology and Ext for projective Lie modules

Let `R` be a commutative ring and `L` an `R`-Lie algebra with projective
underlying module. The native enveloping CE complex resolves the trivial
left module over `U_R(L)`. Lifting that genuine resolution to the joint
carrier universe gives a projective resolution with arbitrary left
coefficients `M`, even when `M` is neither projective nor flat.

The existing exterior-first tensor coordinates and the tensor–Hom
adjunction identify its Yoneda cochains with the native exterior cochains.
The differential remains positive precomposition; the action-and-bracket
formula and its original signs are unchanged. The resulting cohomology
computes linear Ext. Under a free Lie-module hypothesis this is exactly
the existing comparison, with the same objects and maps.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct ModuleCat.Algebra

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]
  (L : Type v) [LieRing L] [LieAlgebra R L]

local notation "U" => UniversalEnvelopingAlgebra R L

local instance projectiveLift_preservesHomology :
    (envelopingLiftFunctor.{u, v, w} R L).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  exact ModuleCat.uliftFunctor_map_exact U S hS

section Projective

variable [Module.Projective R L]

/-- Lift the actual projective enveloping CE resolution to the coefficient
carrier universe. Only the underlying Lie module is assumed projective. -/
def liftedEnvelopingProjectiveResolutionOfProjective :
    ProjectiveResolution (liftedEnvelopingTrivial.{u, v, w} R L) :=
  (envelopingLiftFunctor.{u, v, w} R L).mapProjectiveResolution
    (envelopingProjectiveResolutionOfProjective R L)

/-- The lifted projective resolution has the functorial image of the native
CE complex as its chain complex. -/
@[simp]
theorem liftedEnvelopingProjectiveResolutionOfProjective_complex :
    (liftedEnvelopingProjectiveResolutionOfProjective.{u, v, w} R L).complex =
      (((envelopingLiftFunctor.{u, v, w} R L).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (envelopingComplex R L)) := rfl

/-- Its degree-zero augmentation is the lift of the original augmentation. -/
theorem liftedEnvelopingProjectiveResolutionOfProjective_π_f_zero :
    (liftedEnvelopingProjectiveResolutionOfProjective.{u, v, w} R L).π.f 0 =
      (envelopingLiftFunctor.{u, v, w} R L).map
        ((envelopingAugmentation R L).f 0) :=
  ProjectiveResolution.mapProjectiveResolution_π_f_zero
    (envelopingLiftFunctor.{u, v, w} R L)
    (envelopingProjectiveResolutionOfProjective R L)

variable (M : ModuleCat.{w} U)

/-- The lifted resolution's linear Yoneda cochains with arbitrary left
coefficients, in carrier universe `max u v w`. -/
abbrev liftedEnvelopingHomComplexOfProjective :
    CochainComplex (ModuleCat.{max u v w} R) ℕ :=
  (liftedEnvelopingProjectiveResolutionOfProjective.{u, v, w} R L).complex.linearYonedaObj R
    (liftedLeftCoefficient R L M)

/-- The differential is positive precomposition with the lifted native
CE boundary, with no additional degree sign. -/
theorem liftedEnvelopingHomComplexOfProjective_d_apply (n : ℕ)
    (f : (liftedEnvelopingHomComplexOfProjective R L M).X n) :
    ((liftedEnvelopingHomComplexOfProjective R L M).d n (n + 1)).hom f =
      (liftedEnvelopingProjectiveResolutionOfProjective.{u, v, w} R L).complex.d
        (n + 1) n ≫ f := by
  let P := liftedEnvelopingProjectiveResolutionOfProjective.{u, v, w} R L
  let Y := liftedLeftCoefficient R L M
  have h := P.linearYonedaComplex_g_apply R Y n f
  change ((P.linearYonedaComplex R Y).d n ((ComplexShape.up ℕ).next n)).hom f =
    P.complex.d ((ComplexShape.up ℕ).next n) n ≫ f at h
  have hn : (ComplexShape.up ℕ).next n = n + 1 :=
    ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl)
  rw [hn] at h
  exact h

/-- The original up/down Hom coordinates identify the lifted Yoneda
complex with the native enveloping Hom complex for a projective Lie module. -/
def liftedEnvelopingHomIsoOfProjective :
    liftedEnvelopingHomComplexOfProjective R L M ≅ envelopingHomComplex R L M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (liftedEnvelopingHomCoordinates R L M n).toModuleIso) (by
      intro i j hij
      change i + 1 = j at hij
      subst j
      apply ModuleCat.hom_ext
      rw [envelopingHomComplex_d_succ]
      apply LinearMap.ext
      intro f
      change envelopingHomDifferential R L M i
        (liftedEnvelopingHomCoordinates R L M i f) =
        liftedEnvelopingHomCoordinates R L M (i + 1)
          (((liftedEnvelopingHomComplexOfProjective R L M).d i (i + 1)).hom f)
      rw [liftedEnvelopingHomComplexOfProjective_d_apply]
      ext z
      rfl)

/-- The lifted genuine resolution computes the existing exterior cochain
complex through the native tensor–Hom adjunction. -/
def projectiveEnvelopingCochainIso :
    liftedEnvelopingHomComplexOfProjective R L M ≅ leftCoefficientCochainComplex R L M :=
  liftedEnvelopingHomIsoOfProjective R L M ≪≫ envelopingHomCoefficientIso R L M

/-- In degree `n`, the cochain comparison first removes the two carrier
lifts and then evaluates the enveloping map at the regular coefficient unit. -/
theorem projectiveEnvelopingCochainIso_hom_f_apply (n : ℕ)
    (f : (liftedEnvelopingHomComplexOfProjective R L M).X n) :
    ((projectiveEnvelopingCochainIso R L M).hom.f n).hom f =
      envelopingHomCoordinates R L M n (liftedEnvelopingHomCoordinates R L M n f) := rfl

/-- The inverse extends an exterior cochain by the actual left coefficient
action and then applies the two carrier lifts. -/
theorem projectiveEnvelopingCochainIso_inv_f_apply (n : ℕ)
    (f : (leftCoefficientCochainComplex R L M).X n) :
    ((projectiveEnvelopingCochainIso R L M).inv.f n).hom f =
      (liftedEnvelopingHomCoordinates R L M n).symm
        ((envelopingHomCoordinates R L M n).symm f) := rfl

/-- Exterior cohomology computes linear Ext from the lifted trivial
enveloping module when the Lie module is projective. Coefficients have no
freeness, projectivity, flatness or carrier-size premise. -/
def leftCoefficientHomologyIsoExtOfProjective (n : ℕ) :
    (leftCoefficientCochainComplex R L M).homology n ≅ leftEnvelopingExt R L M n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{max u v w} R)
      (ComplexShape.up ℕ) n).mapIso (projectiveEnvelopingCochainIso R L M).symm ≪≫
    ((liftedEnvelopingProjectiveResolutionOfProjective.{u, v, w} R L).isoExt
      (R := R) n (liftedLeftCoefficient R L M)).symm

end Projective

section FreeSpecialization

variable [Module.Free R L] (M : ModuleCat.{w} U)

/-- Under freeness, the projective lifted resolution is the original
lifted free resolution. Proof fields are irrelevant; all data agree. -/
theorem liftedEnvelopingProjectiveResolutionOfProjective_eq_free :
    liftedEnvelopingProjectiveResolutionOfProjective.{u, v, w} R L =
      liftedEnvelopingProjectiveResolution.{u, v, w} R L := rfl

/-- The projective Hom comparison specializes to the original map. -/
theorem liftedEnvelopingHomIsoOfProjective_eq_free :
    liftedEnvelopingHomIsoOfProjective R L M = liftedEnvelopingHomIso R L M := rfl

/-- The strengthened Ext comparison has exactly the original free-case
map, including the original Hom and lift coordinates. -/
theorem leftCoefficientHomologyIsoExtOfProjective_eq_free (n : ℕ) :
    leftCoefficientHomologyIsoExtOfProjective R L M n =
      leftCoefficientHomologyIsoExt R L M n := by
  simp only [leftCoefficientHomologyIsoExtOfProjective, projectiveEnvelopingCochainIso,
    leftCoefficientHomologyIsoExt, Functor.mapIso_trans, Iso.trans_symm,
    liftedEnvelopingHomIsoOfProjective_eq_free,
    liftedEnvelopingProjectiveResolutionOfProjective_eq_free, Iso.trans_assoc]

end FreeSpecialization

end ChevalleyEilenberg
