/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FunctorImageModelNaturality
import MathlibExtTest.Algebra.Homology.DualNumberScalarCoefficientFixture
import MathlibExtTest.Algebra.Homology.NegativeCyclicCompletionFixture

/-!
# Nonzero scalar-extension values in actual negative-cyclic completion

The scalar map is ℤ→ℤ[ε]/ε², and the source weight is the nonflat module
F₂[T]. The actual scalar basis 1,ε reads the original polynomial in each
mapped finite column, including arbitrarily late native holim coordinates.
The extended mixed differential is nonzero. Multiplication by the genuine
nilpotent scalar ε changes the scalar readout and squares to zero.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped TensorProduct DualNumber
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic

namespace MathlibExtTest.DualNumberScalarCompletionClients

abbrev S := DualNumberScalarCoefficientFixture.S
abbrev f := DualNumberScalarCoefficientFixture.scalar
abbrev SR := DualNumberScalarCoefficientFixture.scalarModule
abbrev P := NegativeCyclicCompletionFixture.polynomial
abbrev M := NegativeCyclicCompletionFixture.model NegativeCyclicCompletionFixture.torsion
abbrev Φ := (ModuleCat.extendScalars f : ModuleCat ℤ ⥤ ModuleCat S)
abbrev F := Φ.mapHomologicalComplex (.up ℤ)
abbrev extended := F.obj M.complex
abbrev A := FunctorImageCompletion.tower Φ M
abbrev holim := FunctorImageCompletion.holim Φ M

/-- The literal scalar coordinate reader, independent of completion. -/
def rawRead (j : Fin 2) (i : ℕ) (n : ℤ) (x : extended.X n) : P :=
  ((TensorProduct.FiniteProjective.read DualNumberScalarCoefficientFixture.scalarDualBasis
    (fun _ : Unit => M.complex.X n) j () x) i).1

theorem rawRead_tmul (j : Fin 2) (i : ℕ) (n : ℤ) (s : SR) (x : M.complex.X n) :
    rawRead j i n (s ⊗ₜ[ℤ] x) =
      (DualNumberScalarCoefficientFixture.scalarCoordinates s j) • (x i).1 := by
  simp [rawRead, TensorProduct.FiniteProjective.read_tmul,
    DualNumberScalarCoefficientFixture.scalarDualBasis, Module.FiniteDualBasis.coefficient]

/-- The native first holim coordinate and actual width-(i+1) projection
are read through the same independently fixed scalar basis. -/
def holimRead (j : Fin 2) (i : ℕ) (n : ℤ) (x : holim.X n) : P :=
  ((TensorProduct.FiniteProjective.read DualNumberScalarCoefficientFixture.scalarDualBasis
    (fun _ : Unit => (FiniteColumns.complex M (i + 1)).X n) j ()
      ((Pi.π (fun k : ℕ => A.obj (op k)) (i + 1)).f n
        (CochainComplex.sequentialHomotopyLimitFirst A n x)))
      ⟨i, Nat.lt_succ_self i⟩).1

theorem completion_read (j : Fin 2) (i : ℕ) (n : ℤ) (s : SR) (x : M.complex.X n) :
    holimRead j i n ((FunctorImageCompletion.comparison Φ M).f n (s ⊗ₜ[ℤ] x)) =
      (DualNumberScalarCoefficientFixture.scalarCoordinates s j) • (x i).1 := by
  have h := ConcreteCategory.congr_hom
    (FunctorImageCompletion.comparison_first_projection Φ M n (i + 1)) (s ⊗ₜ[ℤ] x)
  have hr := congrArg
    (fun y => ((TensorProduct.FiniteProjective.read
      DualNumberScalarCoefficientFixture.scalarDualBasis
      (fun _ : Unit => (FiniteColumns.complex M (i + 1)).X n) j () y)
        ⟨i, Nat.lt_succ_self i⟩).1) h
  simpa [holimRead, ModuleCat.ExtendScalars.map_tmul, TensorProduct.FiniteProjective.read_tmul,
    DualNumberScalarCoefficientFixture.scalarDualBasis, Module.FiniteDualBasis.coefficient,
    FiniteColumns.projection_f, FiniteColumns.restrict, NegativeCyclicCompletionFixture.model]
    using hr

def cycle : extended.X 0 :=
  (1 : SR) ⊗ₜ[ℤ] NegativeCyclicCompletionFixture.everywhere
    NegativeCyclicCompletionFixture.torsion Polynomial.X

def epsilonCycle : extended.X 0 :=
  (ε : SR) ⊗ₜ[ℤ] NegativeCyclicCompletionFixture.everywhere
    NegativeCyclicCompletionFixture.torsion Polynomial.X

def initial : extended.X 0 :=
  (1 : SR) ⊗ₜ[ℤ] NegativeCyclicCompletionFixture.incomingState
    NegativeCyclicCompletionFixture.torsion Polynomial.X

theorem extended_d_read : rawRead 0 1 1 (extended.d 0 1 initial) = Polynomial.X := by
  simp [initial, extended, Functor.mapHomologicalComplex_obj_d, ModuleCat.ExtendScalars.map_tmul,
    rawRead_tmul, NegativeCyclicCompletionFixture.model, NegativeCyclicCompletionFixture.fullComplex,
    CochainComplex.of_d, NegativeCyclicCompletionFixture.raw_apply,
    NegativeCyclicCompletionFixture.previous, NegativeCyclicCompletionFixture.incomingState,
    DualNumberScalarCoefficientFixture.scalarCoordinates]

theorem extended_d_nonzero : extended.d 0 1 initial ≠ 0 := by
  intro h
  have hh := congrArg (fun x => (rawRead 0 1 1 x).coeff 1) h
  rw [extended_d_read] at hh
  norm_num [rawRead] at hh

theorem late_unit_read :
    holimRead 0 137 0 ((FunctorImageCompletion.comparison Φ M).f 0 cycle) = Polynomial.X := by
  rw [cycle, completion_read]
  simp [NegativeCyclicCompletionFixture.everywhere, DualNumberScalarCoefficientFixture.scalarCoordinates]

theorem late_epsilon_read :
    holimRead 1 137 0 ((FunctorImageCompletion.comparison Φ M).f 0 epsilonCycle) = Polynomial.X := by
  rw [epsilonCycle, completion_read]
  simp [NegativeCyclicCompletionFixture.everywhere, DualNumberScalarCoefficientFixture.scalarCoordinates,
    DualNumber.eps]

theorem scalar_epsilon_action : (ε : S) • cycle = epsilonCycle := by
  change (ε : S) • ((1 : SR) ⊗ₜ[ℤ] _) = _
  rw [ModuleCat.ExtendScalars.smul_tmul]
  simp only [mul_one]
  rfl

theorem scalar_epsilon_square : (ε : S) • ((ε : S) • cycle) = 0 := by
  have he : (ε : S) * (ε : S) = 0 := by ext <;> simp [DualNumber.eps]
  rw [smul_smul, he, zero_smul]

/-- The original actual substitution induces the native mapped-column
holim map after scalar extension. -/
def polynomialMap : holim ⟶ holim :=
  FunctorImageModelNaturality.map Φ M M
    (NegativeCyclicCompletionFixture.mixedMap NegativeCyclicCompletionFixture.coefficient)
    (NegativeCyclicCompletionFixture.fullMap NegativeCyclicCompletionFixture.coefficient)
    (NegativeCyclicCompletionFixture.fullMap_normalized NegativeCyclicCompletionFixture.coefficient)

/-- The scalar and original algebra/coefficient maps preserve the actual
late polynomial readout through the native completion map. -/
theorem polynomial_map_read :
    holimRead 0 137 0 (polynomialMap.f 0
      ((FunctorImageCompletion.comparison Φ M).f 0 cycle)) =
        (Polynomial.X : P) ^ 2 + Polynomial.X := by
  have h := ConcreteCategory.congr_hom
    (congrArg (fun g => g.f 0)
      (FunctorImageModelNaturality.comparison_naturality Φ M M
        (NegativeCyclicCompletionFixture.mixedMap NegativeCyclicCompletionFixture.coefficient)
        (NegativeCyclicCompletionFixture.fullMap NegativeCyclicCompletionFixture.coefficient)
        (NegativeCyclicCompletionFixture.fullMap_normalized NegativeCyclicCompletionFixture.coefficient)))
    cycle
  have hr := congrArg (holimRead 0 137 0) h
  simpa [polynomialMap, cycle, Functor.mapHomologicalComplex_map_f,
    ModuleCat.ExtendScalars.map_tmul, completion_read,
    NegativeCyclicCompletionFixture.fullMap,
    MathlibExt.Algebra.Homology.GradedMixedCochainModels.termMap,
    NegativeCyclicCompletionFixture.mixedMap, NegativeCyclicCompletionFixture.factorMap,
    NegativeCyclicCompletionFixture.pairMap, NegativeCyclicCompletionFixture.everywhere,
    NegativeCyclicCompletionFixture.coefficient, NegativeCyclicCompletionFixture.substitution,
    DualNumberScalarCoefficientFixture.scalarCoordinates] using hr

theorem polynomial_map_nonidentity : polynomialMap ≠ 𝟙 holim := by
  intro h
  have hh := congrArg (fun g => (holimRead 0 137 0
    (g.f 0 ((FunctorImageCompletion.comparison Φ M).f 0 cycle))).coeff 2) h
  rw [polynomial_map_read] at hh
  norm_num [late_unit_read] at hh

example : holimRead 0 137 0 (polynomialMap.f 0
    ((FunctorImageCompletion.comparison Φ M).f 0 cycle)) =
      (Polynomial.X : P) ^ 2 + Polynomial.X := polynomial_map_read
example : polynomialMap ≠ 𝟙 holim := polynomial_map_nonidentity

example : ¬ Module.Flat ℤ P := NegativeCyclicCompletionFixture.polynomial_nonflat
example : IsIso (piComparison Φ (fun _ : ℕ => NegativeCyclicCompletionFixture.torsion)) := inferInstance
example : extended.d 0 1 initial ≠ 0 := extended_d_nonzero
example : holimRead 0 137 0 ((FunctorImageCompletion.comparison Φ M).f 0 cycle) = Polynomial.X :=
  late_unit_read
example : holimRead 1 137 0 ((FunctorImageCompletion.comparison Φ M).f 0 epsilonCycle) = Polynomial.X :=
  late_epsilon_read
example : (ε : S) • cycle = epsilonCycle := scalar_epsilon_action
example : (ε : S) • ((ε : S) • cycle) = 0 := scalar_epsilon_square

end MathlibExtTest.DualNumberScalarCompletionClients
