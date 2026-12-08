/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FunctorImageMilnorCompletion
import MathlibExt.Algebra.Homology.ScalarExtensionCompletionUnit
import MathlibExtTest.Algebra.Homology.DualNumberScalarCompletionClients
import MathlibExtTest.Algebra.Homology.NegativeCyclicMilnorPolynomialClients

/-!
# The nonflat augmentation coefficient preserves the input-ring completion API

The actual dual-number quotient S→ℤ acts between two native coefficient
functors. The augmentation coefficient is nonflat over S but finite
projective over the input ring ℤ. Its map kills a proved nonzero ε-valued
polynomial homology class, and the same native mapped-column holim class.
The original unit and both coefficient Milnor comparisons retain the
actual maps. No Connes operator is assigned to an arbitrary coefficient.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped TensorProduct DualNumber
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic

namespace MathlibExtTest.DualNumberAugmentationCompletionClients

abbrev S := DualNumberScalarCoefficientFixture.S
abbrev f := DualNumberScalarCoefficientFixture.scalar
abbrev SR := DualNumberScalarCoefficientFixture.scalarModule
abbrev coefficient := DualNumberScalarCoefficientFixture.coefficient
abbrev M := DualNumberScalarCompletionClients.M
abbrev Φ := (ModuleCat.extendScalars f : ModuleCat ℤ ⥤ ModuleCat S)
abbrev Ψ := (ModuleCat.TensorRestriction.functorForMap f coefficient : ModuleCat ℤ ⥤ ModuleCat S)
abbrev F := Φ.mapHomologicalComplex (.up ℤ)
abbrev H := Ψ.mapHomologicalComplex (.up ℤ)

/-- The native scalar extension first uses its actual tensor engine,
then the original S-linear augmentation coefficient map. -/
def τ : Φ ⟶ Ψ :=
  (ModuleCat.FiniteProjectiveScalarExtension.tensorNatIso f).hom ≫
    (ModuleCat.TensorRestriction.factoryForMap f).map DualNumberScalarCoefficientFixture.quotient

def map : F.obj M.complex ⟶ H.obj M.complex :=
  (τ.mapHomologicalComplex (.up ℤ)).app M.complex

/-- The original nonzero polynomial homology class is carried by the
actual nilpotent scalar coefficient. -/
def epsilonClass : (F.obj M.complex).homology 0 :=
  ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) 0 Φ).app M.complex).inv
    ((ε : SR) ⊗ₜ[ℤ] NegativeCyclicMilnorPolynomialClients.cycleClass Polynomial.X)

/-- A scalar coordinate reader on the original coefficient tensor,
independent of all completion comparisons. -/
def coefficientRead : SR ⊗[ℤ] M.complex.homology 0 →ₗ[ℤ] M.complex.homology 0 :=
  TensorProduct.FiniteProjective.read DualNumberScalarCoefficientFixture.scalarDualBasis
    (fun _ : Unit => M.complex.homology 0) 1 ()

theorem epsilonClass_nonzero : epsilonClass ≠ 0 := by
  intro h
  have hi : Function.Injective
      ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) 0 Φ).app M.complex).inv :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have h0 : (ε : SR) ⊗ₜ[ℤ] NegativeCyclicMilnorPolynomialClients.cycleClass Polynomial.X = 0 :=
    hi (by simpa only [epsilonClass, map_zero] using h)
  have hh := congrArg coefficientRead h0
  have hz : NegativeCyclicMilnorPolynomialClients.cycleClass Polynomial.X = 0 := by
    simpa [coefficientRead, TensorProduct.FiniteProjective.read_tmul,
      DualNumberScalarCoefficientFixture.scalarDualBasis,
      DualNumberScalarCoefficientFixture.scalarCoordinates,
      Module.FiniteDualBasis.coefficient, DualNumber.eps] using hh
  exact NegativeCyclicMilnorPolynomialClients.cycleClass_nonzero hz

/-- The actual coefficient quotient kills the ε coefficient before any
homology or completion comparison is used. -/
theorem coefficient_kills_epsilon (x : M.complex.homology 0) :
    τ.app (M.complex.homology 0) ((ε : SR) ⊗ₜ[ℤ] x) = 0 := by
  simp [τ, NatTrans.comp_app, ModuleCat.FiniteProjectiveScalarExtension.tensorNatIso,
    ModuleCat.TensorRestriction.factoryForMap_map_tmul,
    DualNumberScalarCoefficientFixture.quotient,
    DualNumberScalarCoefficientFixture.augmentation, DualNumber.eps]

/-- Native exact-functor homology naturality keeps the same noninvertible
coefficient map on the actual polynomial class. -/
theorem homology_kills_epsilon : homologyMap map 0 epsilonClass = 0 := by
  have hi : Function.Injective
      ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) 0 Ψ).app M.complex).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.mapHomologyFunctorIso_naturality_transformation
      M.complex 0 Φ Ψ τ) epsilonClass
  have hz : τ.app (M.complex.homology 0)
      (((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) 0 Φ).app M.complex).hom
        epsilonClass) = 0 := by
    simp [epsilonClass, coefficient_kills_epsilon]
  apply hi
  simpa only [map, map_zero, hz] using h

def holimMap : FunctorImageCompletion.holim Φ M ⟶ FunctorImageCompletion.holim Ψ M :=
  FunctorImageCoefficientNaturality.map Φ Ψ τ M

/-- The same actual coefficient class in the native mapped-column holim. -/
def holimEpsilonClass : (FunctorImageCompletion.holim Φ M).homology 0 :=
  homologyMap (FunctorImageCompletion.comparison Φ M) 0 epsilonClass

theorem holimEpsilonClass_nonzero : holimEpsilonClass ≠ 0 := by
  intro h
  have hi : Function.Injective (homologyMap (FunctorImageCompletion.comparison Φ M) 0) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  exact epsilonClass_nonzero (hi (by simpa only [holimEpsilonClass, map_zero] using h))

/-- The actual mapped-column holim map kills the same nonzero class,
through the proved coefficient completion square. -/
theorem holim_kills_epsilon : homologyMap holimMap 0 holimEpsilonClass = 0 := by
  have h := ConcreteCategory.congr_hom
    (FunctorImageCoefficientNaturality.comparison_homology_square Φ Ψ τ M 0) epsilonClass
  simpa [map, holimMap, holimEpsilonClass, homology_kills_epsilon] using h.symm

example : ¬ Module.Flat S coefficient := DualNumberScalarCoefficientFixture.coefficient_nonflat
example : epsilonClass ≠ 0 := epsilonClass_nonzero
example : homologyMap map 0 epsilonClass = 0 := homology_kills_epsilon
example : holimEpsilonClass ≠ 0 := holimEpsilonClass_nonzero
example : homologyMap holimMap 0 holimEpsilonClass = 0 := holim_kills_epsilon

example : (CompletionMilnor.sequence M 0).mapNatTrans τ ≫
    (FunctorImageCompletion.milnorIso Ψ M 0).hom =
    (FunctorImageCompletion.milnorIso Φ M 0).hom ≫
      sequentialMilnorShortComplexMap
        (FunctorImageCompletion.difference_epi Φ M)
        (FunctorImageCompletion.difference_epi Ψ M)
        (Functor.whiskerLeft (ColumnTower.tower M) (τ.mapHomologicalComplex (.up ℤ)))
        (-1) 0 (by omega) :=
  FunctorImageCoefficientNaturality.milnor_square Φ Ψ τ M 0

example : ((ModuleCat.ScalarExtensionCompletionUnit.unitComplex f).app M.complex).f 0 =
    (ModuleCat.extendRestrictScalarsAdj f).unit.app (M.complex.X 0) :=
  ModuleCat.ScalarExtensionCompletionUnit.unitComplex_f f M.complex 0

example : (FunctorImageMilnorCompletion.sequence Ψ M 0).ShortExact :=
  FunctorImageMilnorCompletion.sequence_shortExact Ψ M 0

end MathlibExtTest.DualNumberAugmentationCompletionClients
