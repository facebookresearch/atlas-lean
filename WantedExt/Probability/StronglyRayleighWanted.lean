/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProductMeasure
public import MathlibExt.Algebra.MvPolynomial.Stable

@[expose] public section

open MeasureTheory MvPolynomial
open scoped BigOperators ComplexOrder

namespace WantedExt.Probability.StronglyRayleighWanted

/-- A probability law on binary configurations with the product measurable space. -/
abbrev BinaryLaw (I : Type*) := ProbabilityMeasure (I → Bool)

/-- The average squarefree monomial of the occupied sites. -/
noncomputable def generatingPolynomial {F : Type*} [Fintype F] (μ : BinaryLaw F) :
    MvPolynomial F ℂ := by
  classical
  exact ∑ x : F → Bool, C (((μ : Measure (F → Bool)) {x}).toReal : ℂ) *
    ∏ i : F, if x i = true then X i else 1

/-- A finite law is strongly Rayleigh when its generating polynomial is real stable. -/
def StronglyRayleighFinite {F : Type*} [Fintype F] (μ : BinaryLaw F) : Prop :=
  (generatingPolynomial μ).IsRealStable

/-- Every finite marginal is strongly Rayleigh, in particular for countable index sets. -/
def StronglyRayleigh {I : Type*} (μ : BinaryLaw I) : Prop :=
  ∀ s : Finset I, StronglyRayleighFinite
    (ProbabilityMeasure.map μ (s.restrict : (I → Bool) → s → Bool))

/-- All-occupied cylinder probabilities are the kernel's principal minors, including the
empty principal minor. -/
def IsDeterminantalLaw {I : Type*} (μ : BinaryLaw I) (K : Matrix I I ℂ) : Prop := by
  classical
  exact ∀ s : Finset I,
    (((μ : Measure (I → Bool)) (cylinder s {fun _ ↦ true})).toReal : ℂ) =
      (K.submatrix (↑) (↑) : Matrix s s ℂ).det

/-- A Hermitian kernel whose finite principal compressions lie between zero and identity
in the positive-semidefinite order. -/
def PositiveContractionKernel {I : Type*} (K : Matrix I I ℂ) : Prop := by
  classical
  exact K.IsHermitian ∧ ∀ s : Finset I,
    (K.submatrix (↑) (↑) : Matrix s s ℂ).PosSemidef ∧
      ((1 : Matrix s s ℂ) - (K.submatrix (↑) (↑) : Matrix s s ℂ)).PosSemidef

/-- Left translation acts on configurations by inverse translation of the sites. -/
def leftShift {Γ α : Type*} [Group Γ] (g : Γ) (x : Γ → α) : Γ → α :=
  fun h ↦ x (g⁻¹ * h)

/-- Every left shift preserves the binary law. -/
def InvariantBinaryLaw {Γ : Type*} [Group Γ] (μ : BinaryLaw Γ) : Prop :=
  ∀ g : Γ, MeasurePreserving (leftShift g) (μ : Measure (Γ → Bool))
    (μ : Measure (Γ → Bool))

/-- Simultaneous left translation of both kernel arguments preserves its entries. -/
def TranslationInvariantKernel {Γ : Type*} [Group Γ] (K : Matrix Γ Γ ℂ) : Prop :=
  ∀ g h k : Γ, K (g * h) (g * k) = K h k

/-- Independent uniform closed-unit-interval labels at every site. -/
noncomputable def iidUnitLabels (I : Type*) : Measure (I → unitInterval) :=
  Measure.infinitePi (fun _ : I ↦ (volume : Measure unitInterval))

/-- A measurable factor with the prescribed law and equivariance at every label configuration. -/
structure IsEquivariantIIDFactor {Γ : Type*} [Group Γ] (μ : BinaryLaw Γ)
    (φ : (Γ → unitInterval) → (Γ → Bool)) : Prop where
  measurable : Measurable φ
  equivariant : ∀ g u, φ (leftShift g u) = leftShift g (φ u)
  map_eq : Measure.map φ (iidUnitLabels Γ) = (μ : Measure (Γ → Bool))

/-- Specification of strongly Rayleigh generating polynomials and determinantal cylinder laws.
Finite generating polynomials are multiaffine and fixed by coefficient conjugation, so real
stability reduces to nonvanishing in the open upper half-plane. Countable laws use every finite
marginal. Determinantal identities concern all-occupied cylinders; positive-contraction kernels,
law invariance, kernel invariance, and pointwise equivariant IID factors are separate conditions.
The statement uses finite and countable index types and a countable group; decidable equality
supports the finite sums and principal minors.

Source: [StronglyRayleighDPP.lean, lines 15–130]
(https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/StronglyRayleighDPP.lean#L15-L130).
-/
theorem_wanted generatingPolynomial_cylinderLaw_spec
    (F I Γ : Type*) [Fintype F] [DecidableEq F] [Countable I]
    [Group Γ] [Countable Γ] [DecidableEq Γ]
    (μF : BinaryLaw F) (μI : BinaryLaw I) (μΓ : BinaryLaw Γ)
    (K : Matrix Γ Γ ℂ) (φ : (Γ → unitInterval) → (Γ → Bool)) :
    (∀ z : F → ℂ, eval z (generatingPolynomial μF) =
      ∑ x : F → Bool, (((μF : Measure (F → Bool)) {x}).toReal : ℂ) *
        ∏ i : F, if x i = true then z i else 1) ∧
    (∀ i : F, (generatingPolynomial μF).degreeOf i ≤ 1) ∧
    map (starRingEnd ℂ) (generatingPolynomial μF) = generatingPolynomial μF ∧
    (StronglyRayleighFinite μF ↔
      ∀ z : F → ℂ, (∀ i, 0 < (z i).im) → eval z (generatingPolynomial μF) ≠ 0) ∧
    (StronglyRayleigh μI ↔ ∀ s : Finset I,
      StronglyRayleighFinite
        (ProbabilityMeasure.map μI (s.restrict : (I → Bool) → s → Bool))) ∧
    (IsDeterminantalLaw μΓ K ↔ ∀ s : Finset Γ,
      (((μΓ : Measure (Γ → Bool)) (cylinder s {fun _ ↦ true})).toReal : ℂ) =
        (K.submatrix (↑) (↑) : Matrix s s ℂ).det) ∧
    (PositiveContractionKernel K ↔ K.IsHermitian ∧ ∀ s : Finset Γ,
      (K.submatrix (↑) (↑) : Matrix s s ℂ).PosSemidef ∧
        ((1 : Matrix s s ℂ) - (K.submatrix (↑) (↑) : Matrix s s ℂ)).PosSemidef) ∧
    (InvariantBinaryLaw μΓ ↔ ∀ g : Γ,
      Measurable (leftShift g : (Γ → Bool) → (Γ → Bool)) ∧
        Measure.map (leftShift g) (μΓ : Measure (Γ → Bool)) = (μΓ : Measure (Γ → Bool))) ∧
    (TranslationInvariantKernel K ↔ ∀ g h k : Γ, K (g * h) (g * k) = K h k) ∧
    (IsEquivariantIIDFactor μΓ φ ↔ Measurable φ ∧
      (∀ g u, φ (leftShift g u) = leftShift g (φ u)) ∧
        Measure.map φ (iidUnitLabels Γ) = (μΓ : Measure (Γ → Bool)))

end WantedExt.Probability.StronglyRayleighWanted
