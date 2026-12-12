/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.LowRankRecovery
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance

/-!
# Bidimensionally linked matrix factorization

A coordinate is a group label paired with a coordinate in that group. A module has
one nonempty set of row groups and one nonempty set of column groups. Its factors live
only on the selected coordinates; its matrix is zero outside their Cartesian product.
The estimator optimizes over supported matrices without a prescribed rank.

Source: E. F. Lock, J. Y. Park and K. A. Hoadley, *Bidimensional linked matrix factorization
for pan-omics pan-cancer analysis*, Ann. Appl. Stat. 16 (2022), 193–215,
https://doi.org/10.1214/21-aoas1495, §§4–9 (numbering of arXiv:2002.02601).
-/

@[expose] public noncomputable section

namespace Domains.Biology.Omics.BidimensionalFactorization

open Matrix ProbabilityTheory MeasureTheory
open MathlibExt.LinearAlgebra.Matrix.LowRankRecovery (nuclearNorm)
open scoped BigOperators Matrix.Norms.Frobenius NNReal

variable {I J : ℕ} {κ : Type*}

/-- Coordinates in the concatenation of groups of sizes `m i`. -/
abbrev Coord (m : Fin I → ℕ) := (i : Fin I) × Fin (m i)

/-- A nonempty row-group subset paired with a nonempty column-group subset. Using this
whole type as the module index enumerates each possible support exactly once. -/
abbrev Rectangle (I J : ℕ) :=
  {s : Finset (Fin I) // s.Nonempty} × {s : Finset (Fin J) // s.Nonempty}

/-- Retain all coordinates of the selected groups. -/
abbrev Active (m : Fin I → ℕ) (s : Finset (Fin I)) := {a : Coord m // a.1 ∈ s}

/-- The full real data matrix, with block `(i,j)` of size `m i × n j`. -/
abbrev DataMatrix (m : Fin I → ℕ) (n : Fin J → ℕ) := Matrix (Coord m) (Coord n) ℝ

/-- A loading for each active row and a score for each active column, with `q` latent factors. -/
structure Factors (m : Fin I → ℕ) (n : Fin J → ℕ) (p : Rectangle I J) (q : ℕ) where
  left : Matrix (Active m p.1.val) (Fin q) ℝ
  right : Matrix (Active n p.2.val) (Fin q) ℝ

/-- Multiply the two factors on their common rectangle and extend by zero. -/
def Factors.component {m : Fin I → ℕ} {n : Fin J → ℕ} {p : Rectangle I J} {q : ℕ}
    (f : Factors m n p q) : DataMatrix m n := Matrix.of fun a b =>
  if h : a.1 ∈ p.1.val ∧ b.1 ∈ p.2.val then
    (f.left * f.rightᵀ) ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

/-- The constraint in the convex program is a zero pattern, not a rank constraint;
entries inside a selected block are allowed to vanish. -/
def Supported {m : Fin I → ℕ} {n : Fin J → ℕ} (P : κ → Rectangle I J)
    (S : κ → DataMatrix m n) : Prop := ∀ k a b,
  (a.1 ∉ (P k).1.val ∨ b.1 ∉ (P k).2.val) → S k a b = 0

/-- Scaled stochastic model. The entries of the residual are jointly independent,
centered, unit-variance and sub-Gaussian; the MGF variance proxy need not be one.
The prescribed factor width of a signal component is its rank, not a bound on the fit. -/
def IsLinkedModel [Fintype κ] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : Fin I → ℕ} {n : Fin J → ℕ} {P : κ → Rectangle I J}
    {q : κ → ℕ} (f : (k : κ) → Factors m n (P k) (q k)) (X E : Ω → DataMatrix m n) : Prop :=
  (∀ k, (f k).component.rank = q k) ∧
  (∀ᵐ ω ∂μ, X ω = (∑ k, (f k).component) + E ω) ∧
  iIndepFun (fun ab : Coord m × Coord n => fun ω => E ω ab.1 ab.2) μ ∧
  ∀ a b, Measurable (fun ω => E ω a b) ∧ (∫ ω, E ω a b ∂μ) = 0 ∧
    variance (fun ω => E ω a b) μ = 1 ∧ ∃ c : ℝ≥0, HasSubgaussianMGF (fun ω => E ω a b) c μ

/-- Square-root dimension weight, computed on the selected coordinates only. -/
def sizeWeight (m : Fin I → ℕ) (n : Fin J → ℕ) (p : Rectangle I J) : ℝ :=
  Real.sqrt (↑(∑ i ∈ p.1.val, m i) : ℝ) + Real.sqrt (↑(∑ j ∈ p.2.val, n j) : ℝ)

/-- Weighted sum of nuclear norms of the individual module matrices, not of their sum. -/
def penalty [Fintype κ] {m : Fin I → ℕ} {n : Fin J → ℕ} (w : κ → ℝ)
    (S : κ → DataMatrix m n) : ℝ := ∑ k, w k * nuclearNorm (S k)

/-- Half the squared Frobenius residual plus the structured penalty. -/
def objective [Fintype κ] {m : Fin I → ℕ} {n : Fin J → ℕ} (X : DataMatrix m n)
    (w : κ → ℝ) (S : κ → DataMatrix m n) : ℝ := ‖X - ∑ k, S k‖ ^ 2 / 2 + penalty w S

/-- Global optimality in equation (7) of the published article: the module rectangles `P`
and penalty weights `w` are fixed; only the supported component matrices vary. -/
def IsEstimate [Fintype κ] {m : Fin I → ℕ} {n : Fin J → ℕ} (P : κ → Rectangle I J)
    (X : DataMatrix m n) (w : κ → ℝ) (S : κ → DataMatrix m n) : Prop :=
  Supported P S ∧ ∀ T, Supported P T → objective X w S ≤ objective X w T

/-- Some data require this module: the minimum is attained, and no minimizer omits it.
This distinguishes a necessary component from one that can be nonzero only because of a tie. -/
def CanBeRequired [Fintype κ] (m : Fin I → ℕ) (n : Fin J → ℕ) (P : κ → Rectangle I J)
    (w : κ → ℝ) (k : κ) : Prop := ∃ X : DataMatrix m n,
  (∃ S, IsEstimate P X w S) ∧ ∀ S, IsEstimate P X w S → S k ≠ 0

/-- Separate uniform positive-integer coverage of the row and column group indicators. -/
def MarginalCover (P : κ → Rectangle I J) (k : κ) (s : Finset κ) : Prop :=
  k ∉ s ∧ ∃ r c : ℕ, 0 < r ∧ 0 < c ∧
    (∀ i, (s.filter fun l => i ∈ (P l).1.val).card = if i ∈ (P k).1.val then r else 0) ∧
    (∀ j, (s.filter fun l => j ∈ (P l).2.val).card = if j ∈ (P k).2.val then c else 0)

/-- Uniform positive-integer coverage of the actual Cartesian blocks of a module. -/
def BlockCover (P : κ → Rectangle I J) (k : κ) (s : Finset κ) : Prop :=
  k ∉ s ∧ ∃ r : ℕ, 0 < r ∧ ∀ i j,
    (s.filter fun l => i ∈ (P l).1.val ∧ j ∈ (P l).2.val).card =
      if i ∈ (P k).1.val ∧ j ∈ (P k).2.val then r else 0

/-- Positive part of a thin SVD. A zero component has no active directions. -/
structure CompactSVD {a b : Type*} [Fintype a] [Fintype b] (S : Matrix a b ℝ) where
  rank : ℕ
  left : Matrix a (Fin rank) ℝ
  right : Matrix b (Fin rank) ℝ
  value : Fin rank → ℝ
  positive : ∀ t, 0 < value t
  left_orthonormal : leftᵀ * left = 1
  right_orthonormal : rightᵀ * right = 1
  reconstruct : S = left * diagonal value * rightᵀ

/-- Within each row group (respectively column group), restrict and pool the left
(respectively right) singular vectors from every participating module. Distinct directions
retain their indices, so even two equal vectors from different modules fail independence. -/
def IndependentDirections {m : Fin I → ℕ} {n : Fin J → ℕ} (P : κ → Rectangle I J)
    {S : κ → DataMatrix m n} (D : (k : κ) → CompactSVD (S k)) : Prop :=
  (∀ i : Fin I, LinearIndependent ℝ (fun t : {t : (k : κ) × Fin (D k).rank // i ∈ (P t.1).1.val} =>
    fun a : Fin (m i) => (D t.val.1).left ⟨i, a⟩ t.val.2)) ∧
  (∀ j : Fin J, LinearIndependent ℝ (fun t : {t : (k : κ) × Fin (D k).rank // j ∈ (P t.1).2.val} =>
    fun b : Fin (n j) => (D t.val.1).right ⟨j, b⟩ t.val.2))

/-- A supported decomposition of `Y` that minimizes the penalty with weights `w` among
all supported decompositions with the same total signal. The identification theorem takes
`w` to be `sizeWeight`; this definition neither fixes that choice nor requires uniqueness. -/
def IsLeastPenalty [Fintype κ] {m : Fin I → ℕ} {n : Fin J → ℕ} (P : κ → Rectangle I J)
    (Y : DataMatrix m n) (w : κ → ℝ) (S : κ → DataMatrix m n) : Prop :=
  Supported P S ∧ (∑ k, S k) = Y ∧
    ∀ T, Supported P T → (∑ k, T k) = Y → penalty w S ≤ penalty w T

/-- Half-scaled least squares with ridge penalties on the active loading and score entries. -/
def ridgeObjective [Fintype κ] {m : Fin I → ℕ} {n : Fin J → ℕ} {P : κ → Rectangle I J}
    {q : κ → ℕ} (X : DataMatrix m n) (w : κ → ℝ) (f : (k : κ) → Factors m n (P k) (q k)) : ℝ :=
  ‖X - ∑ k, (f k).component‖ ^ 2 / 2 + ∑ k, w k * (‖(f k).left‖ ^ 2 + ‖(f k).right‖ ^ 2) / 2

/-- Joint density at the observed data and free factors: independent unit-variance Gaussian
errors, and independent centered Gaussian loading and score entries of variance `1 / w k`.
Inactive entries are structural zeros, not draws from a density. Used for positive weights. -/
def jointDensity [Fintype κ] {m : Fin I → ℕ} {n : Fin J → ℕ} {P : κ → Rectangle I J}
    {q : κ → ℕ} (X : DataMatrix m n) (w : κ → ℝ≥0) (f : (k : κ) → Factors m n (P k) (q k)) : ℝ :=
  (∏ a, ∏ b, gaussianPDFReal ((∑ k, (f k).component) a b) 1 (X a b)) *
  ∏ k, (∏ a, ∏ t, gaussianPDFReal 0 (w k)⁻¹ ((f k).left a t)) *
    (∏ b, ∏ t, gaussianPDFReal 0 (w k)⁻¹ ((f k).right b t))

end Domains.Biology.Omics.BidimensionalFactorization
