/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExtTest.Algebra.Homology.MilnorCoefficientFunctorClients

/-!
# Noninvertible coefficient change on actual polynomial homology classes

The first-coordinate map ℤ²→ℤ combines with the actual substitution
T↦T²+T. Native homology and the tensor unitor read the resulting class as
T²+T. The second coefficient gives a nonzero source class which is killed
by this map. Thus the coefficient Milnor transformation genuinely allows
noninvertible maps on the actual homology, not only formal object diagrams.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped TensorProduct
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic

namespace MathlibExtTest.MilnorCoefficientUnitProjectionClients

abbrev P := NegativeCyclicCompletionFixture.polynomial
abbrev U := FiniteProjectiveProductInverse.Ucat
abbrev Z := ModuleCat.of ℤ ℤ
abbrev Φ := (ModuleCat.tensorBifunctorAt ℤ).obj U
abbrev Ψ := (ModuleCat.tensorBifunctorAt ℤ).obj Z
abbrev M := NegativeTensorCompletion.original
abbrev N := NegativeTensorCompletion.normalized
abbrev NZ := TensorCoefficients.model Z M
abbrev projection := MilnorCoefficientFunctorClients.projection

/-- This map uses both the actual coefficient projection and the original
nonidentity polynomial complex map. -/
def map : N.complex ⟶ NZ.complex :=
  TensorCoefficientNaturality.map projection M M
    (NegativeCyclicCompletionFixture.fullMap NegativeCyclicCompletionFixture.coefficient)

/-- The unit reader uses only native homology and the tensor unitor,
independently of the coefficient Milnor sequence comparison. -/
def read : NZ.complex.homology 0 ⟶ NegativeCyclicCompletionFixture.torsion :=
  ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) 0 Ψ).app M.complex).hom ≫
    (TensorProduct.lid ℤ (M.complex.homology 0)).toModuleIso.hom ≫
      NegativeCyclicMilnorPolynomialClients.sourceRead

def input (u : U) : N.complex.homology 0 :=
  TensorMilnorCoefficients.middleMap U M N 0
    (u ⊗ₜ[ℤ] NegativeCyclicMilnorPolynomialClients.cycleClass Polynomial.X)

def image (u : U) : NZ.complex.homology 0 := homologyMap map 0 (input u)

/-- The actual coefficient homology map has the computed native class,
with no output comparison hypothesis. -/
theorem image_formula (u : U) :
    image u = ((HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) 0 Ψ).app M.complex).inv
      (projection u ⊗ₜ[ℤ] NegativeCyclicMilnorPolynomialClients.cycleClass
        ((Polynomial.X : P) ^ 2 + Polynomial.X)) := by
  have h := ConcreteCategory.congr_hom
    (TensorCoefficientNaturality.homologyIso_naturality projection M M
      (NegativeCyclicCompletionFixture.fullMap NegativeCyclicCompletionFixture.coefficient) 0)
        (u ⊗ₜ[ℤ] NegativeCyclicMilnorPolynomialClients.cycleClass Polynomial.X)
  simpa [image, input, map, NegativeCyclicMilnorPolynomialClients.middle_is_native,
    TensorCoefficientNaturality.homologyIso, ModuleCat.tensorHomAt, TensorProduct.map_tmul,
    NegativeCyclicMilnorPolynomialClients.cycleClass_coefficient,
    NegativeCyclicCompletionFixture.coefficient, NegativeCyclicCompletionFixture.substitution] using h.symm

/-- The native unit reader returns the actual polynomial substitution
scaled by the first input coefficient. -/
theorem image_read (u : U) :
    read (image u) = projection u • ((Polynomial.X : P) ^ 2 + Polynomial.X) := by
  rw [image_formula]
  simp [read, TensorProduct.lid_tmul,
    NegativeCyclicMilnorPolynomialClients.sourceRead_cycleClass]

theorem first_image_read :
    read (image FiniteProjectiveProductInverse.e0) = (Polynomial.X : P) ^ 2 + Polynomial.X := by
  rw [image_read]
  simp [projection, MilnorCoefficientFunctorClients.projection, FiniteProjectiveProductInverse.e0]

theorem second_image_zero : image FiniteProjectiveProductInverse.e1 = 0 := by
  rw [image_formula]
  simp [projection, MilnorCoefficientFunctorClients.projection, FiniteProjectiveProductInverse.e1]

/-- The original second-coefficient class is detected by an independent
native finite coordinate before the projection is applied. -/
theorem second_input_nonzero : input FiniteProjectiveProductInverse.e1 ≠ 0 := by
  intro h
  have hi : Function.Injective (TensorMilnorCoefficients.middleMap U M N 0) := by
    rw [NegativeCyclicMilnorPolynomialClients.middle_is_native]
    exact (ModuleCat.mono_iff_injective _).mp inferInstance
  have h0 : FiniteProjectiveProductInverse.e1 ⊗ₜ[ℤ]
      NegativeCyclicMilnorPolynomialClients.cycleClass Polynomial.X = 0 :=
    hi (by simpa only [input, map_zero] using h)
  let r := TensorProduct.FiniteProjective.read FiniteProjectiveProductInverse.coordinates
    (fun _ : Unit => M.complex.homology 0) 1 ()
  have hh := congrArg r h0
  have hz : NegativeCyclicMilnorPolynomialClients.cycleClass Polynomial.X = 0 := by
    simpa [r, TensorProduct.FiniteProjective.read_tmul,
      FiniteProjectiveProductInverse.coordinates, FiniteProjectiveProductInverse.e1,
      Module.FiniteDualBasis.coefficient] using hh
  exact NegativeCyclicMilnorPolynomialClients.cycleClass_nonzero hz

theorem homology_map_noninjective : ¬ Function.Injective (homologyMap map 0) := by
  intro h
  exact second_input_nonzero (h (by simpa only [image, map_zero] using second_image_zero))

example : read (image FiniteProjectiveProductInverse.e0) =
    (Polynomial.X : P) ^ 2 + Polynomial.X := first_image_read
example : (read (image FiniteProjectiveProductInverse.e0)).coeff 2 = 1 := by
  rw [first_image_read]; norm_num
example : input FiniteProjectiveProductInverse.e1 ≠ 0 := second_input_nonzero
example : image FiniteProjectiveProductInverse.e1 = 0 := second_image_zero
example : ¬ Function.Injective (homologyMap map 0) := homology_map_noninjective

end MathlibExtTest.MilnorCoefficientUnitProjectionClients
