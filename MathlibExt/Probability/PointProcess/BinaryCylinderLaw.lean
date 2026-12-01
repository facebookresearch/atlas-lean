/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from the OpenAI math repository (`openai/math`):
`lean/ComparatorChallenges/StronglyRayleighDPP.lean`,
revision `3344da59991ed94f9ba711217b29c1d760badfa6`, lines 15–62 and 98–130.
Project authors (formalization catalog preamble): OpenAI.
File-history author: Anonymous. The source file has no separate copyright notice.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProductMeasure
public import MathlibExt.Algebra.MvPolynomial.Stable

/-!
# Binary cylinder laws

A binary law is a probability measure on configurations with the product σ-algebra. We define
finite marginals, generating polynomials, the strongly Rayleigh property, and determinantal
cylinder identities. Finite marginal conditions apply to arbitrary index types, including the
countable sets of interest. On groups we distinguish shift invariance of a law from entrywise
invariance of a kernel, and specify pointwise equivariant factors of IID uniform labels.
-/

@[expose] public section

open Finset MeasureTheory MvPolynomial
open scoped BigOperators ComplexOrder

/-- A probability law on binary configurations with the product measurable space. -/
abbrev BinaryCylinderLaw (I : Type*) := ProbabilityMeasure (I → Bool)

namespace BinaryCylinderLaw

variable {I F Γ : Type*}

/-- The event that a binary configuration agrees with `x` at every site of `s`. -/
def cylinder (s : Finset I) (x : s → Bool) : Set (I → Bool) := s.restrict ⁻¹' {x}

/-- The pushforward of a binary law by restriction to a finite set of sites. -/
noncomputable def marginal (μ : BinaryCylinderLaw I) (s : Finset I) : BinaryCylinderLaw s := by
  have h : Measurable (s.restrict : (I → Bool) → s → Bool) := measurable_restrict s
  refine ⟨(μ : Measure (I → Bool)).map s.restrict, ⟨?_⟩⟩
  rw [Measure.map_apply h MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- An atom of a finite marginal has the mass of the corresponding cylinder. -/
theorem marginal_apply_singleton (μ : BinaryCylinderLaw I) (s : Finset I) (x : s → Bool) :
    (μ.marginal s : Measure (s → Bool)) {x} = (μ : Measure (I → Bool)) (cylinder s x) := by
  change Measure.map s.restrict (μ : Measure (I → Bool)) {x} = _
  exact Measure.map_apply (measurable_restrict s) (measurableSet_singleton x)

open scoped Classical in
/-- Average the squarefree monomial of the occupied sites using the real atom masses. -/
noncomputable def generatingPolynomial [Fintype F] (μ : BinaryCylinderLaw F) :
    MvPolynomial F ℂ :=
  ∑ x : F → Bool, C (((μ : Measure (F → Bool)) {x}).toReal : ℂ) *
    ∏ i : F, if x i = true then X i else 1

open scoped Classical in
/-- Evaluation is the expectation of the product of the arguments at the occupied sites. -/
theorem eval_generatingPolynomial [Fintype F] (μ : BinaryCylinderLaw F) (z : F → ℂ) :
    eval z μ.generatingPolynomial =
      ∑ x : F → Bool, (((μ : Measure (F → Bool)) {x}).toReal : ℂ) *
        ∏ i : F, if x i = true then z i else 1 := by
  simp only [generatingPolynomial, map_sum, map_mul, eval_C, map_prod]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : x i = true <;> simp [hi]

/-- The generating polynomial has real coefficients: conjugating them fixes the polynomial. -/
theorem map_star_generatingPolynomial [Fintype F] (μ : BinaryCylinderLaw F) :
    MvPolynomial.map (starRingEnd ℂ) μ.generatingPolynomial = μ.generatingPolynomial := by
  classical
  have hreal (r : ℝ) : (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := by simp
  simp only [generatingPolynomial, map_sum, map_mul, map_prod]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [MvPolynomial.map_C, hreal]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : x i = true <;> simp [hi]

/-- The generating polynomial is multiaffine, since each site contributes at most one factor. -/
theorem degreeOf_generatingPolynomial_le [Fintype F] (μ : BinaryCylinderLaw F) (i : F) :
    μ.generatingPolynomial.degreeOf i ≤ 1 := by
  classical
  unfold generatingPolynomial
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le_iff.mpr ?_)
  intro x _
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le i _ _).trans ?_)
  calc
    (∑ j : F, (if x j = true then (X j : MvPolynomial F ℂ) else 1).degreeOf i) ≤
        ∑ j : F, if j = i then 1 else 0 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : x j = true
      · simp [hj, degreeOf_X, eq_comm]
      · simp [hj]
    _ = 1 := by simp

/-- A finite binary law is strongly Rayleigh when its generating polynomial is real stable. -/
def StronglyRayleighFinite [Fintype F] (μ : BinaryCylinderLaw F) : Prop :=
  μ.generatingPolynomial.IsRealStable

/-- A binary law is strongly Rayleigh when every finite marginal is strongly Rayleigh. -/
def StronglyRayleigh (μ : BinaryCylinderLaw I) : Prop :=
  ∀ s : Finset I, (μ.marginal s).StronglyRayleighFinite

/-- The principal compression of a kernel to a finite set of sites. -/
def principalCompression (K : I → I → ℂ) (s : Finset I) : Matrix s s ℂ :=
  fun i j ↦ K i.1 j.1

/-- A complex matrix is a positive contraction if it and its complement in the identity
are positive semidefinite. In particular, both matrices are Hermitian. -/
def PositiveContractionMatrix [DecidableEq F] (K : Matrix F F ℂ) : Prop :=
  K.PosSemidef ∧ (1 - K).PosSemidef

/-- A kernel is a positive contraction if every finite principal compression is one.
Hermitian symmetry of the kernel follows from the condition on its two-site compressions. -/
def PositiveContractionKernel (K : I → I → ℂ) : Prop := by
  classical
  exact ∀ s : Finset I, PositiveContractionMatrix (principalCompression K s)

/-- For every finite set of sites, including the empty set, the mass of the event that they are
all occupied equals the corresponding principal minor. The kernel condition is separate. -/
def IsDeterminantalLaw (μ : BinaryCylinderLaw I) (K : I → I → ℂ) : Prop := by
  classical
  exact ∀ s : Finset I,
    (((μ : Measure (I → Bool)) (cylinder s (fun _ ↦ true))).toReal : ℂ) =
      (principalCompression K s).det

/-- The left action of a group on configurations by inverse translation of the sites. -/
def leftShift {α : Type*} [Group Γ] (g : Γ) (x : Γ → α) : Γ → α :=
  fun h ↦ x (g⁻¹ * h)

/-- A law is left-shift invariant when every left shift preserves its measure. -/
def InvariantBinaryLaw [Group Γ] (μ : BinaryCylinderLaw Γ) : Prop :=
  ∀ g : Γ, Measure.map (leftShift g) (μ : Measure (Γ → Bool)) = (μ : Measure (Γ → Bool))

/-- A kernel is left-translation invariant when translating both sites leaves its entries fixed. -/
def TranslationInvariantKernel [Group Γ] (K : Γ → Γ → ℂ) : Prop :=
  ∀ g h k : Γ, K (g * h) (g * k) = K h k

/-- Labels in the closed unit interval, with its canonical uniform probability measure. -/
abbrev UnitLabel := Set.Icc (0 : ℝ) 1

/-- The product of independent uniform closed-unit-interval labels, one at each site. -/
noncomputable def iidUnitLabels (I : Type*) : ProbabilityMeasure (I → UnitLabel) :=
  (Measure.infinitePi (fun _ : I ↦ (volume : Measure UnitLabel))).toProbabilityMeasure

/-- A specified map is a factor of the IID label law if it is measurable, commutes with each
left shift at every label configuration, and pushes the IID law forward to the given law. -/
structure IsEquivariantIIDFactor [Group Γ] (μ : BinaryCylinderLaw Γ)
    (φ : (Γ → UnitLabel) → (Γ → Bool)) : Prop where
  measurable : Measurable φ
  equivariant : ∀ g u, φ (leftShift g u) = leftShift g (φ u)
  map_eq : Measure.map φ (iidUnitLabels Γ : Measure (Γ → UnitLabel)) = (μ : Measure (Γ → Bool))

/-- The given law is the pushforward of IID uniform labels by an everywhere left-equivariant
measurable map. This is the factor property used for laws on countable groups. -/
def HasEquivariantIIDFactor [Group Γ] (μ : BinaryCylinderLaw Γ) : Prop :=
  ∃ φ, IsEquivariantIIDFactor μ φ

end BinaryCylinderLaw
