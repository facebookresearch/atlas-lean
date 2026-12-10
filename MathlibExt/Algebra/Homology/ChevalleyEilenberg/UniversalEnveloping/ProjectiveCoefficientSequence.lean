/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveCoefficientNaturality
public import MathlibExt.CategoryTheory.Linear.Yoneda.ProjectiveExactness
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Short exact coefficients and projective CE cohomology

Each term of the lifted native projective enveloping resolution is a
projective object. Its represented linear Hom therefore preserves short
exact coefficient sequences. The existing Hom-coordinate isomorphism
transfers this exactness to the actual exterior cochain functor.

A short exact sequence of arbitrary left coefficients gives a short exact
sequence of exterior cochain complexes and the native cohomology connecting
maps. This requires projectivity of the Lie module, with no coefficient
projectivity or flatness. All connecting signs are those of the native
homology sequence applied to the unchanged cochain differential.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ModuleCat.Algebra

namespace ChevalleyEilenberg

variable (R : Type u) [CommRing R]
  (L : Type v) [LieRing L] [LieAlgebra R L] [Module.Projective R L]

local notation "U" => UniversalEnvelopingAlgebra R L

/-- The represented linear Hom functor at the degree-`n` term of the
lifted genuine projective resolution, evaluated on lifted coefficients. -/
abbrev projectiveCoefficientTermFunctor (n : ℕ) : ModuleCat.{w} U ⥤ ModuleCat.{max u v w} R :=
  ModuleCat.uliftFunctor.{max u v, w} U ⋙
    ((linearCoyoneda R (ModuleCat.{max u v w} U)).obj
      (op ((liftedEnvelopingProjectiveResolutionOfProjective.{u, v, w} R L).complex.X n)))

instance projectiveCoefficientTermFunctor_preservesFiniteLimits (n : ℕ) :
    PreservesFiniteLimits (projectiveCoefficientTermFunctor R L n) := by
  infer_instance

instance projectiveCoefficientTermFunctor_preservesFiniteColimits (n : ℕ) :
    PreservesFiniteColimits (projectiveCoefficientTermFunctor R L n) := by
  let Q := liftedEnvelopingProjectiveResolutionOfProjective.{u, v, w} R L
  letI : Projective (Q.complex.X n) := Q.projective n
  change PreservesFiniteColimits (ModuleCat.uliftFunctor.{max u v, w} U ⋙
    ((linearCoyoneda R (ModuleCat.{max u v w} U)).obj (op (Q.complex.X n))))
  infer_instance

/-- The actual tensor–Hom and lift coordinate isomorphism identifies the
represented term functor with the degree-`n` exterior cochain functor. -/
def projectiveCoefficientTermIso (n : ℕ) :
    projectiveCoefficientTermFunctor R L n ≅
      projectiveLeftCochainFunctor R L ⋙
        HomologicalComplex.eval (ModuleCat.{max u v w} R) (ComplexShape.up ℕ) n :=
  NatIso.ofComponents
    (fun M => (HomologicalComplex.eval (ModuleCat.{max u v w} R) (ComplexShape.up ℕ) n).mapIso
      (projectiveEnvelopingCochainIso R L M)) (by
        intro M N g
        have h := congrArg (fun f => f.f n) (projectiveEnvelopingCochainIso_naturality R L g)
        simpa only [HomologicalComplex.comp_f] using h)

instance projectiveLeftCochainFunctor_eval_preservesFiniteLimits (n : ℕ) :
    PreservesFiniteLimits (projectiveLeftCochainFunctor R L ⋙
      HomologicalComplex.eval (ModuleCat.{max u v w} R) (ComplexShape.up ℕ) n) :=
  preservesFiniteLimits_of_natIso (projectiveCoefficientTermIso R L n)

instance projectiveLeftCochainFunctor_eval_preservesFiniteColimits (n : ℕ) :
    PreservesFiniteColimits (projectiveLeftCochainFunctor R L ⋙
      HomologicalComplex.eval (ModuleCat.{max u v w} R) (ComplexShape.up ℕ) n) :=
  preservesFiniteColimits_of_natIso (projectiveCoefficientTermIso R L n)

/-- The actual sequence of exterior cochain complexes associated to a
coefficient sequence. -/
abbrev projectiveCoefficientSequence (S : ShortComplex (ModuleCat.{w} U)) :
    ShortComplex (CochainComplex (ModuleCat.{max u v w} R) ℕ) :=
  S.map (projectiveLeftCochainFunctor R L)

/-- Every short exact sequence of arbitrary left coefficients remains
short exact on the native exterior cochain complexes. -/
theorem projectiveCoefficientSequence_shortExact
    (S : ShortComplex (ModuleCat.{w} U)) (hS : S.ShortExact) :
    (projectiveCoefficientSequence R L S).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  letI := hS.mono_f
  letI := hS.epi_g
  change (S.map (projectiveLeftCochainFunctor R L ⋙
    HomologicalComplex.eval (ModuleCat.{max u v w} R) (ComplexShape.up ℕ) n)).ShortExact
  exact hS.map _

/-- The native connecting map from degree `n` of the quotient coefficient
cohomology to degree `n+1` of the submodule coefficient cohomology. -/
def projectiveCoefficientConnecting (S : ShortComplex (ModuleCat.{w} U))
    (hS : S.ShortExact) (n : ℕ) :
    (leftCoefficientCochainComplex R L S.X₃).homology n ⟶
      (leftCoefficientCochainComplex R L S.X₁).homology (n + 1) :=
  (projectiveCoefficientSequence_shortExact R L S hS).δ n (n + 1)
    (ComplexShape.up_mk _ _ rfl)

/-- The incoming coefficient cohomology map is killed by the connecting
map. -/
@[reassoc]
theorem projectiveCoefficientConnecting_comp_incoming
    (S : ShortComplex (ModuleCat.{w} U)) (hS : S.ShortExact) (n : ℕ) :
    HomologicalComplex.homologyMap (projectiveCoefficientCochainMap R L S.g) n ≫
      projectiveCoefficientConnecting R L S hS n = 0 :=
  (projectiveCoefficientSequence_shortExact R L S hS).comp_δ n (n + 1)
    (ComplexShape.up_mk _ _ rfl)

/-- The connecting map is killed by the outgoing coefficient cohomology
map in degree `n+1`. -/
@[reassoc]
theorem projectiveCoefficientConnecting_comp_outgoing
    (S : ShortComplex (ModuleCat.{w} U)) (hS : S.ShortExact) (n : ℕ) :
    projectiveCoefficientConnecting R L S hS n ≫
      HomologicalComplex.homologyMap (projectiveCoefficientCochainMap R L S.f) (n + 1) = 0 :=
  (projectiveCoefficientSequence_shortExact R L S hS).δ_comp n (n + 1)
    (ComplexShape.up_mk _ _ rfl)

/-- Exactness at quotient coefficient cohomology. -/
theorem projectiveCoefficientCohomology_exact_quotient
    (S : ShortComplex (ModuleCat.{w} U)) (hS : S.ShortExact) (n : ℕ) :
    (ShortComplex.mk
      (HomologicalComplex.homologyMap (projectiveCoefficientCochainMap R L S.g) n)
      (projectiveCoefficientConnecting R L S hS n)
      (projectiveCoefficientConnecting_comp_incoming R L S hS n)).Exact :=
  (projectiveCoefficientSequence_shortExact R L S hS).homology_exact₃ n (n + 1)
    (ComplexShape.up_mk _ _ rfl)

/-- Exactness at submodule coefficient cohomology after the connecting
map. -/
theorem projectiveCoefficientCohomology_exact_submodule
    (S : ShortComplex (ModuleCat.{w} U)) (hS : S.ShortExact) (n : ℕ) :
    (ShortComplex.mk
      (projectiveCoefficientConnecting R L S hS n)
      (HomologicalComplex.homologyMap (projectiveCoefficientCochainMap R L S.f) (n + 1))
      (projectiveCoefficientConnecting_comp_outgoing R L S hS n)).Exact :=
  (projectiveCoefficientSequence_shortExact R L S hS).homology_exact₁ n (n + 1)
    (ComplexShape.up_mk _ _ rfl)

/-- Exactness at middle coefficient cohomology in every degree. -/
theorem projectiveCoefficientCohomology_exact_middle
    (S : ShortComplex (ModuleCat.{w} U)) (hS : S.ShortExact) (n : ℕ) :
    (S.map (projectiveLeftCohomologyFunctor R L n)).Exact := by
  exact (projectiveCoefficientSequence_shortExact R L S hS).homology_exact₂ n

end ChevalleyEilenberg
