/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.TensorCoefficientNaturality
import MathlibExtTest.LinearAlgebra.TensorProduct.FiniteProjectiveProductInverseTests

/-!
# Nonflat weight modules and finite-projective tensor completion

The original characteristic-two polynomial model has nonzero incoming
mixed differential. The finite-projective coefficient is ℤ², with a
nonidentity shear; the polynomial map sends T to T²+T. The clients read
late full-product and native holim coordinates, and preserve both actual
coefficient and homology squares. The polynomial weight modules remain
nonflat over ℤ throughout.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped TensorProduct
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

namespace MathlibExtTest.NegativeTensorCompletion

abbrev P := NegativeCyclicCompletionFixture.polynomial
abbrev U := FiniteProjectiveProductInverse.Ucat
abbrev F := (ModuleCat.tensorBifunctorAt ℤ).obj U
abbrev FC := F.mapHomologicalComplex (.up ℤ)
abbrev original := NegativeCyclicCompletionFixture.model NegativeCyclicCompletionFixture.torsion
abbrev normalized := TensorCoefficients.model U original
abbrev tower := ColumnTower.tower normalized

def shear : U ⟶ U := ModuleCat.ofHom FiniteProjectiveProductInverse.shear

def coefficientMap : normalized.complex ⟶ normalized.complex :=
  TensorCoefficientNaturality.map shear original original (NegativeCyclicCompletionFixture.fullMap NegativeCyclicCompletionFixture.coefficient)

abbrev mixedCoefficientMap :=
  TensorCoefficientNaturality.mixedMap shear (NegativeCyclicCompletionFixture.mixedMap NegativeCyclicCompletionFixture.coefficient)

theorem coefficientMap_normalized :
    IsNegativeCyclicMap mixedCoefficientMap 0 normalized normalized coefficientMap :=
  TensorCoefficientNaturality.map_isNegativeCyclic shear (NegativeCyclicCompletionFixture.mixedMap NegativeCyclicCompletionFixture.coefficient)
    original original (NegativeCyclicCompletionFixture.fullMap NegativeCyclicCompletionFixture.coefficient) (NegativeCyclicCompletionFixture.fullMap_normalized NegativeCyclicCompletionFixture.coefficient)

/-- Read the first actual finite-dual-basis coefficient, then its first
polynomial entry. This reader is independent of the completion map. -/
def read : U ⊗[ℤ] (P × P) →ₗ[ℤ] P :=
  (LinearMap.fst ℤ P P).comp
    (TensorProduct.FiniteProjective.read FiniteProjectiveProductInverse.coordinates (fun _ : Unit => P × P) 0 ())

@[simp]
theorem read_tmul (u : U) (x : P × P) :
    read (u ⊗ₜ[ℤ] x) = u 0 • x.1 := by
  simp [read, TensorProduct.FiniteProjective.read_tmul, FiniteProjectiveProductInverse.coordinates,
    Module.FiniteDualBasis.coefficient]

def initial : normalized.complex.X 0 :=
  FiniteProjectiveProductInverse.e0 ⊗ₜ[ℤ] NegativeCyclicCompletionFixture.incomingState NegativeCyclicCompletionFixture.torsion Polynomial.X

def lateCycle : normalized.complex.X 0 :=
  FiniteProjectiveProductInverse.e0 ⊗ₜ[ℤ] NegativeCyclicCompletionFixture.everywhere NegativeCyclicCompletionFixture.torsion Polynomial.X

theorem differential_read :
    (normalized.termIso 1).hom (normalized.complex.d 0 1 initial) 1 =
      FiniteProjectiveProductInverse.e0 ⊗ₜ[ℤ] ((Polynomial.X : P), 0) := by
  simp [normalized, TensorCoefficients.model, initial, NegativeCyclicCompletionFixture.model, NegativeCyclicCompletionFixture.fullComplex,
    CochainComplex.of_d, NegativeCyclicCompletionFixture.raw_apply, NegativeCyclicCompletionFixture.previous, NegativeCyclicCompletionFixture.incomingState,
    ModuleCat.tensorBifunctorAt, ModuleCat.tensorHomAt, TensorCoefficients.termIso]

theorem differential_nonzero : normalized.complex.d 0 1 initial ≠ 0 := by
  intro h
  have hc := congrArg (fun x => read ((normalized.termIso 1).hom x 1)) h
  rw [differential_read] at hc
  have hp : (Polynomial.X : P) = 0 := by simpa [FiniteProjectiveProductInverse.e0] using hc
  have he := congrArg (fun p : P => p.coeff 1) hp
  norm_num at he

theorem lateCycle_closed : normalized.complex.d 0 1 lateCycle = 0 := by
  change TensorProduct.map LinearMap.id (original.complex.d 0 1).hom
    (FiniteProjectiveProductInverse.e0 ⊗ₜ[ℤ] NegativeCyclicCompletionFixture.everywhere NegativeCyclicCompletionFixture.torsion Polynomial.X) = 0
  rw [TensorProduct.map_tmul, NegativeCyclicCompletionFixture.everywhere_cycle]
  simp

theorem lateCycle_read : read ((normalized.termIso 0).hom lateCycle 137) = Polynomial.X := by
  simp [normalized, TensorCoefficients.model, lateCycle, TensorCoefficients.termIso,
    NegativeCyclicCompletionFixture.model, NegativeCyclicCompletionFixture.everywhere, FiniteProjectiveProductInverse.e0]

theorem lateCycle_nonzero : lateCycle ≠ 0 := by
  intro h
  have hc := congrArg (fun x => (read ((normalized.termIso 0).hom x 137)).coeff 1) h
  rw [lateCycle_read] at hc
  norm_num at hc

/-- The two coefficient completion routes are the actual written native
maps, with no separately supplied completion outcome. -/
def completion : normalized.complex ⟶ HomotopyCompletion.holim normalized :=
  FC.map (HomotopyCompletion.comparison original) ≫
    (TensorCompletionCoefficients.holimIso U original normalized).hom

theorem completion_is_original : completion = HomotopyCompletion.comparison normalized := by
  rw [completion, TensorCompletionCoefficients.comparison_naturality,
    TensorCoefficients.comparison_model, Category.id_comp]

/-- Read column i through the native first cone coordinate and the actual
width-(i+1) quotient. No full-product reader is defined using completion. -/
def holimColumn (n : ℤ) (i : ℕ) :
    (HomotopyCompletion.holim normalized).X n →ₗ[ℤ] U ⊗[ℤ] (P × P) :=
  (LinearMap.proj ⟨i, Nat.lt_succ_self i⟩).comp
    (((Pi.π (fun k : ℕ => tower.obj (op k)) (i + 1)).f n).hom.comp
      (CochainComplex.sequentialHomotopyLimitFirst tower n).hom)

theorem completion_column (n : ℤ) (u : U) (x : original.complex.X n) (i : ℕ) :
    holimColumn n i (completion.f n (u ⊗ₜ[ℤ] x)) = u ⊗ₜ[ℤ] x i := by
  have h := ConcreteCategory.congr_hom
    (TensorCompletionCoefficients.completion_first_projection U original normalized n (i + 1))
      (u ⊗ₜ[ℤ] x)
  have hi := congrArg (fun y => y ⟨i, Nat.lt_succ_self i⟩) h
  simpa [completion, holimColumn, TensorColumnCoefficients.stageIso,
    TensorColumnCoefficients.termIso, NegativeCyclicCompletionFixture.model, NegativeCyclicCompletionFixture.fullComplex, NegativeCyclicCompletionFixture.graded,
    NegativeCyclicCompletionFixture.factor, FiniteColumns.projection, FiniteColumns.restrict,
    ModuleCat.tensorBifunctorAt, ModuleCat.tensorHomAt] using hi

theorem completion_late_read :
    read (holimColumn 0 137 (completion.f 0 lateCycle)) = Polynomial.X := by
  rw [lateCycle, completion_column]
  simp [NegativeCyclicCompletionFixture.everywhere, FiniteProjectiveProductInverse.e0]

theorem completion_second :
    completion.f 0 ≫ CochainComplex.sequentialHomotopyLimitSecond tower 0 = 0 :=
  TensorCompletionCoefficients.completion_second U original normalized 0

def changedInput : normalized.complex.X 0 :=
  FiniteProjectiveProductInverse.e1 ⊗ₜ[ℤ] NegativeCyclicCompletionFixture.everywhere NegativeCyclicCompletionFixture.torsion Polynomial.X

theorem changed_coordinate :
    (normalized.termIso 0).hom (coefficientMap.f 0 changedInput) 137 =
      (FiniteProjectiveProductInverse.e0 + FiniteProjectiveProductInverse.e1) ⊗ₜ[ℤ] (((Polynomial.X : P) ^ 2 + Polynomial.X), 0) := by
  have he : FiniteProjectiveProductInverse.shear FiniteProjectiveProductInverse.e1 = FiniteProjectiveProductInverse.e0 + FiniteProjectiveProductInverse.e1 := by
    ext j; fin_cases j <;> simp [FiniteProjectiveProductInverse.shear, FiniteProjectiveProductInverse.e0, FiniteProjectiveProductInverse.e1]
  simp [coefficientMap, TensorCoefficientNaturality.map, changedInput, shear,
    normalized, TensorCoefficients.model, TensorCoefficients.termIso,
    NegativeCyclicCompletionFixture.fullMap, GradedMixedCochainModels.termMap, NegativeCyclicCompletionFixture.mixedMap, NegativeCyclicCompletionFixture.factorMap,
    NegativeCyclicCompletionFixture.pairMap, NegativeCyclicCompletionFixture.coefficient, NegativeCyclicCompletionFixture.substitution, NegativeCyclicCompletionFixture.everywhere, he,
    ModuleCat.tensorBifunctorAt, ModuleCat.tensorHomAt]

theorem changed_polynomial_read :
    (read ((normalized.termIso 0).hom (coefficientMap.f 0 changedInput) 137)).coeff 2 = 1 := by
  rw [changed_coordinate]
  norm_num [FiniteProjectiveProductInverse.e0, FiniteProjectiveProductInverse.e1]

example : ¬ Module.Flat ℤ P := NegativeCyclicCompletionFixture.polynomial_nonflat
example : normalized.complex.d 0 1 initial ≠ 0 := differential_nonzero
example : normalized.complex.d 0 1 lateCycle = 0 := lateCycle_closed
example : lateCycle ≠ 0 := lateCycle_nonzero
example : read ((normalized.termIso 0).hom lateCycle 137) = Polynomial.X := lateCycle_read
example : read (holimColumn 0 137 (completion.f 0 lateCycle)) = Polynomial.X := completion_late_read
example : completion.f 0 ≫ CochainComplex.sequentialHomotopyLimitSecond tower 0 = 0 :=
  completion_second
example : (read ((normalized.termIso 0).hom (coefficientMap.f 0 changedInput) 137)).coeff 2 = 1 :=
  changed_polynomial_read
example : IsNegativeCyclicMap mixedCoefficientMap 0 normalized normalized coefficientMap :=
  coefficientMap_normalized

example : HomotopyCompletion.comparison normalized ≫
    TensorCoefficientNaturality.completionMap shear (NegativeCyclicCompletionFixture.mixedMap NegativeCyclicCompletionFixture.coefficient)
      original original (NegativeCyclicCompletionFixture.fullMap NegativeCyclicCompletionFixture.coefficient) (NegativeCyclicCompletionFixture.fullMap_normalized NegativeCyclicCompletionFixture.coefficient) =
    coefficientMap ≫ HomotopyCompletion.comparison normalized :=
  TensorCoefficientNaturality.completion_naturality shear (NegativeCyclicCompletionFixture.mixedMap NegativeCyclicCompletionFixture.coefficient)
    original original (NegativeCyclicCompletionFixture.fullMap NegativeCyclicCompletionFixture.coefficient) (NegativeCyclicCompletionFixture.fullMap_normalized NegativeCyclicCompletionFixture.coefficient)

example : ModuleCat.tensorHomAt ℤ shear
    (homologyMap (NegativeCyclicCompletionFixture.fullMap
      NegativeCyclicCompletionFixture.coefficient) 0) ≫
      (TensorCoefficientNaturality.homologyIso (U := U) original 0).hom =
    (TensorCoefficientNaturality.homologyIso (U := U) original 0).hom ≫
      homologyMap coefficientMap 0 :=
  TensorCoefficientNaturality.homologyIso_naturality shear original original
    (NegativeCyclicCompletionFixture.fullMap NegativeCyclicCompletionFixture.coefficient) 0

end MathlibExtTest.NegativeTensorCompletion
