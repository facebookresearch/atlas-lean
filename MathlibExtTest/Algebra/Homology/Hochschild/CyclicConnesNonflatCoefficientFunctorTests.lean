/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesCoefficientNativeTriangle
import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesCoefficientWindowComparison
import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesResearcherFunctor
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic

/-!
# Nonflat coefficient functor and native boundary clients

The fixed algebra and the ground coefficient are polynomial rings of
characteristic two viewed over ℤ. The coefficient translation is nonidentity.
The actual coefficient sequences, long-exact windows, native triangle boundary
and resolved homotopy-category comparisons accept this nonflat module directly.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open ModuleCat.Algebra.Hochschild.CyclicConnes.SBIComparison

namespace ModuleCat.Algebra.Hochschild.NonflatCoefficientFunctorTests

private abbrev F := ZMod 2
private abbrev A := Polynomial F
private abbrev M := Polynomial F
private abbrev Mobj := ModuleCat.of ℤ M
private def square : A →ₐ[ℤ] A := (Polynomial.aeval ((Polynomial.X : A) ^ 2)).restrictScalars ℤ
private def translation : M →ₐ[ℤ] M := (Polynomial.aeval ((Polynomial.X : M) + 1)).restrictScalars ℤ
private def f : Mobj ⟶ Mobj := ModuleCat.ofHom translation.toLinearMap

example : ¬ Module.Flat ℤ M := by
  intro h
  letI : Module.Flat ℤ M := h
  have hr : IsRegular (2 : ℤ) := by constructor <;> intro x y h <;> omega
  have hi : Function.Injective (fun x : M => (2 : ℤ) • x) :=
    Module.Flat.isSMulRegular_of_isRegular hr
  have h2 : (2 : M) = 0 := by change Polynomial.C (2 : F) = 0; norm_num
  exact one_ne_zero (hi (by norm_num [zsmul_eq_mul, h2]))

example : f ≠ 𝟙 Mobj := by
  intro h
  have he := congrArg (fun g : Mobj ⟶ Mobj => (g.hom Polynomial.X).coeff 0) h
  norm_num [f, translation] at he

example : ((alternatingCoefficientSequence ℤ A).obj Mobj).ShortExact :=
  alternatingCoefficientSequence_shortExact ℤ A Mobj

example : ((regularCoefficientSequence ℤ A).obj Mobj).ShortExact :=
  regularCoefficientSequence_shortExact ℤ A Mobj

example : IsIso (coefficientWindowIso ℤ A Mobj 0).hom := by infer_instance

example : (alternatingCoefficientSequence_shortExact ℤ A Mobj).δ 2 1 rfl ≫
      HomologicalComplex.homologyMap ((alternatingCoefficientSequence ℤ A).map f).τ₁ 1 =
    HomologicalComplex.homologyMap ((alternatingCoefficientSequence ℤ A).map f).τ₃ 2 ≫
      (alternatingCoefficientSequence_shortExact ℤ A Mobj).δ 2 1 rfl :=
  alternatingCoefficientBoundary_naturality ℤ A f 2 1 rfl

example : (regularCoefficientSequence_shortExact ℤ A Mobj).δ 2 1 rfl ≫
      HomologicalComplex.homologyMap ((regularCoefficientSequence ℤ A).map f).τ₁ 1 =
    HomologicalComplex.homologyMap ((regularCoefficientSequence ℤ A).map f).τ₃ 2 ≫
      (regularCoefficientSequence_shortExact ℤ A Mobj).δ 2 1 rfl :=
  regularCoefficientBoundary_naturality ℤ A f 2 1 rfl

example : (HomotopyCategory.homologyFunctor (ModuleCat ℤ) (.up ℤ) 0).homologySequenceδ
      (CochainComplex.mappingCone.triangleh (alternatingCoefficientCochainSequence ℤ A Mobj).f)
        (-2) (-1) (by norm_num) =
    (HomotopyCategory.homologyFunctorFactors (ModuleCat ℤ) (.up ℤ) (-2)).hom.app _ ≫
      HomologicalComplex.homologyMap
        (CochainComplex.mappingCone.descShortComplex
          (alternatingCoefficientCochainSequence ℤ A Mobj)) (-2) ≫
      (alternatingCoefficientCochain_shortExact ℤ A Mobj).δ (-2) (-1) (by norm_num) ≫
      (HomotopyCategory.homologyFunctorFactors (ModuleCat ℤ) (.up ℤ) (-1)).inv.app _ :=
  coefficientNativeTriangleBoundary ℤ A Mobj 2 1 rfl

private abbrev K := CyclicCoefficients.cyclicModel.{0} ℤ A
private abbrev G := ResolvedCoefficientTensor.homotopyFunctor ℤ K

example : G.map (f + 𝟙 Mobj) = G.map f + 𝟙 (G.obj Mobj) := by
  rw [G.map_add, G.map_id]

example :
    ResolvedCoefficientTensor.homotopyBaseChange ℤ
        (CyclicCoefficients.algebraMap ℤ square) f ≫
      (CyclicConnes.Researcher.coefficientFunctorComparison ℤ A).hom.app Mobj =
    (CyclicConnes.Researcher.coefficientFunctorComparison ℤ A).hom.app Mobj ≫
      ResolvedCoefficientTensor.homotopyBaseChange ℤ
        (CyclicConnes.liftedRegularTotalMap ℤ A square) f :=
  CyclicConnes.Researcher.coefficientFunctorComparison_baseChange ℤ A square f

example :
    (ResolvedCoefficientTensor.homotopyFunctorHomologyIso ℤ K 1).inv.app Mobj ≫
      (HomotopyCategory.homologyFunctor (ModuleCat ℤ) (.down ℕ) 1).map
        ((CyclicConnes.Researcher.coefficientFunctorComparison ℤ A).hom.app Mobj) ≫
      (ResolvedCoefficientTensor.homotopyFunctorHomologyIso ℤ
        (CyclicConnes.liftedRegularTotal.{0, 0, 0} ℤ A) 1).hom.app Mobj =
    (CyclicConnes.resolvedComparisonIso ℤ A Mobj 1).hom :=
  CyclicConnes.Researcher.coefficientFunctorComparison_homology ℤ A Mobj 1

example : coefficientWindowMap ℤ A Mobj 0 ≫
      HomologicalComplex.HomologySequence.mapComposableArrows₅
        ((regularCoefficientSequence ℤ A).map f)
        (regularCoefficientSequence_shortExact ℤ A Mobj)
        (regularCoefficientSequence_shortExact ℤ A Mobj) 1 0 rfl =
    HomologicalComplex.HomologySequence.mapComposableArrows₅
        ((alternatingCoefficientSequence ℤ A).map f)
        (alternatingCoefficientSequence_shortExact ℤ A Mobj)
        (alternatingCoefficientSequence_shortExact ℤ A Mobj) 1 0 rfl ≫
      coefficientWindowMap ℤ A Mobj 0 :=
  coefficientWindow_naturality ℤ A f 0

end ModuleCat.Algebra.Hochschild.NonflatCoefficientFunctorTests
