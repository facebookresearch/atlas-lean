/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.KInjective.ExactRightAdjoint
public import MathlibExt.Algebra.Homology.KInjective.SingleCriterion
public import MathlibExt.Algebra.Homology.CochainComplex.ExactFunctorTestComplex
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# The exact left-adjoint criterion for KI transport

An additive functor preserves cochain K-injectives when it sends every
native integer KI complex to a native KI complex. The single-object
criterion recovers preservation of injective objects from that condition.

For an adjunction L⊣R with enough injectives in the codomain of L, universal
KI preservation by R is equivalent to preservation of finite limits by L.
The forward implication uses the existing injective-object converse to
earn preservation of monomorphisms; the native left-adjoint colimits and
mono/cokernel theorem earn exactness. The reverse implication is the
actual unit/counit KI transport from the frozen exact-right-adjoint API.

Composition and functor isomorphisms retain the original complex images.
Exactness of R is imposed separately when a KI-model unit is mapped; it
does not follow from right-adjoint status and is not enough by itself.
-/

@[expose] public noncomputable section

universe uC vC uD vD uE vE

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]

/-- Preservation of the native KI condition on arbitrary integer
cochain complexes, with the actual degreewise functor image. -/
class PreservesCochainKInjectives (R : C ⥤ D) [R.Additive] : Prop where
  preserves {J : CochainComplex C ℤ} : J.IsKInjective →
    ((R.mapHomologicalComplex (.up ℤ)).obj J).IsKInjective

instance isKInjective_map_of_preserves (R : C ⥤ D) [R.Additive]
    [R.PreservesCochainKInjectives] (J : CochainComplex C ℤ) [J.IsKInjective] :
    ((R.mapHomologicalComplex (.up ℤ)).obj J).IsKInjective :=
  PreservesCochainKInjectives.preserves inferInstance

/-- The native single-complex chart detects preservation of injective
objects from universal KI preservation, without assuming enough injectives. -/
theorem preservesInjectiveObjects_of_preservesCochainKInjectives
    (R : C ⥤ D) [R.Additive] [R.PreservesCochainKInjectives] : R.PreservesInjectiveObjects where
  injective_obj {I} hI := by
    letI := hI
    letI := CochainComplex.isKInjective_single_zero_of_injective I
    let e := (HomologicalComplex.singleMapHomologicalComplex R (.up ℤ) 0).app I
    letI : ((HomologicalComplex.single D (.up ℤ) 0).obj (R.obj I)).IsKInjective :=
      CochainComplex.isKInjective_of_iso e
    exact CochainComplex.injective_of_isKInjective_single_zero (R.obj I)

/-- Functor isomorphism transport uses the actual native complex-level
isomorphism; the original complex and its degree labels are retained. -/
theorem preservesCochainKInjectives_of_iso
    {R S : C ⥤ D} [R.Additive] [S.Additive] [R.PreservesCochainKInjectives]
    (e : R ≅ S) : S.PreservesCochainKInjectives where
  preserves {J} hJ := by
    letI := hJ
    exact CochainComplex.isKInjective_of_iso ((NatIso.mapHomologicalComplex e (.up ℤ)).app J)

/-- The native composition chart identifies the staged KI image with
the actual composite functor image. -/
instance preservesCochainKInjectives_comp (R : C ⥤ D) (S : D ⥤ E)
    [R.Additive] [S.Additive] [R.PreservesCochainKInjectives] [S.PreservesCochainKInjectives] :
    (R ⋙ S).PreservesCochainKInjectives where
  preserves {J} hJ := by
    letI := hJ
    let e := (Functor.mapHomologicalComplexCompIso (Iso.refl (R ⋙ S)) (.up ℤ)).app J
    exact CochainComplex.isKInjective_of_iso e

/-- Exactness of the image functor separately preserves the actual
unit-QI, while KI preservation supplies the actual target KI complex. -/
theorem mapKInjectiveModel (R : C ⥤ D) [R.Additive] [R.PreservesCochainKInjectives]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    {K J : CochainComplex C ℤ} (u : K ⟶ J) [QuasiIso u] [J.IsKInjective] :
    QuasiIso ((R.mapHomologicalComplex (.up ℤ)).map u) ∧
      ((R.mapHomologicalComplex (.up ℤ)).obj J).IsKInjective := by
  constructor <;> infer_instance

/-- An actual cochain model square remains the SAME square after the
functor image. This is a map equation, not an assumed derived reader square. -/
@[reassoc]
theorem mapKInjectiveModel_square (R : C ⥤ D) [R.Additive]
    {K K' J J' : CochainComplex C ℤ} (u : K ⟶ J) (u' : K' ⟶ J')
    (f : K ⟶ K') (g : J ⟶ J') (h : u ≫ g = f ≫ u') :
    (R.mapHomologicalComplex (.up ℤ)).map u ≫ (R.mapHomologicalComplex (.up ℤ)).map g =
      (R.mapHomologicalComplex (.up ℤ)).map f ≫ (R.mapHomologicalComplex (.up ℤ)).map u' := by
  rw [← Functor.map_comp, h, Functor.map_comp]

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {L : D ⥤ C} {R : C ⥤ D} [R.Additive] (adj : L ⊣ R)

local instance : L.Additive := adj.left_adjoint_additive

/-- The exact left adjoint earns universal native KI preservation by R;
no exactness or faithfulness of R is inferred or assumed here. -/
theorem preservesCochainKInjectives_of_exact_left
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] : R.PreservesCochainKInjectives where
  preserves {J} hJ := by
    letI := hJ
    exact adj.isKInjective_map_of_exact_leftAdjoint J

/-- Enough injectives makes the left-adjoint exactness condition necessary
as well as sufficient for universal right-adjoint KI transport. -/
theorem preservesCochainKInjectives_iff_preservesFiniteLimits_left [EnoughInjectives C] :
    R.PreservesCochainKInjectives ↔ PreservesFiniteLimits L := by
  letI : L.IsLeftAdjoint := adj.isLeftAdjoint
  letI : PreservesColimits L := inferInstance
  constructor
  · intro hR
    letI := hR
    letI : R.PreservesInjectiveObjects :=
      Functor.preservesInjectiveObjects_of_preservesCochainKInjectives R
    letI : L.PreservesMonomorphisms :=
      Functor.preservesMonomorphisms_of_adjunction_of_preservesInjectiveObjects adj
    letI : L.PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels L
    exact Functor.preservesFiniteLimits_of_preservesHomology L
  · intro hL
    letI := hL
    exact adj.preservesCochainKInjectives_of_exact_left

/-- It suffices to test the right adjoint on the single complexes of
injective objects: the actual single-object chart recovers preservation
of injectives, and the native adjunction converse earns left exactness. -/
theorem preservesCochainKInjectives_iff_injective_single_images [EnoughInjectives C] :
    R.PreservesCochainKInjectives ↔
      ∀ (I : C), Injective I →
        ((R.mapHomologicalComplex (.up ℤ)).obj
          ((HomologicalComplex.single C (.up ℤ) 0).obj I)).IsKInjective := by
  constructor
  · intro h I hI
    letI := h
    letI := hI
    letI := CochainComplex.isKInjective_single_zero_of_injective I
    infer_instance
  · intro h
    letI : R.PreservesInjectiveObjects :=
      { injective_obj := fun {I} hI => by
          letI := h I hI
          let e := (HomologicalComplex.singleMapHomologicalComplex R (.up ℤ) 0).app I
          letI := CochainComplex.isKInjective_of_iso e
          exact CochainComplex.injective_of_isKInjective_single_zero (R.obj I) }
    letI : L.PreservesMonomorphisms :=
      Functor.preservesMonomorphisms_of_adjunction_of_preservesInjectiveObjects adj
    letI : L.IsLeftAdjoint := adj.isLeftAdjoint
    letI : PreservesColimits L := inferInstance
    letI : L.PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels L
    letI : PreservesFiniteLimits L := Functor.preservesFiniteLimits_of_preservesHomology L
    exact adj.preservesCochainKInjectives_of_exact_left

/-- Universal right-adjoint KI transport is tested by actual images of
the short-exact three-term complexes under the left adjoint. These are
the same complexes used by the concrete restriction obstruction. -/
theorem preservesCochainKInjectives_iff_shortExact_test_images [EnoughInjectives C] :
    R.PreservesCochainKInjectives ↔
      ∀ (S : ShortComplex D), S.ShortExact →
        ((L.mapHomologicalComplex (.up ℤ)).obj S.cochainTestComplex).Acyclic := by
  letI : L.IsLeftAdjoint := adj.isLeftAdjoint
  letI : PreservesFiniteColimits L := inferInstance
  rw [adj.preservesCochainKInjectives_iff_preservesFiniteLimits_left]
  constructor
  · intro h
    exact (Functor.exact_iff_acyclic_shortExact_tests L).mp ⟨h, inferInstance⟩
  · intro h
    exact ((Functor.exact_iff_acyclic_shortExact_tests L).mpr h).1

end CategoryTheory.Adjunction
