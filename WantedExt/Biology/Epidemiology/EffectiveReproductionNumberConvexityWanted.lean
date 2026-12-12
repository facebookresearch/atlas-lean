/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Convexity and concavity of the effective reproduction number in the vaccination strategy

For `ι` groups and a next-generation matrix `K ≥ 0` indexed by `ι`, an all-or-nothing
vaccination strategy is `η : ι → ℝ` with each `η i ∈ [0, 1]` (the fraction of group `i` left
unvaccinated), and the **effective reproduction number** is
`R_e(η) = ρ(K Diag(η))`, the spectral radius of `K` composed with the diagonal matrix of `η`.
`R_e 0 = 0`, `R_e 1 = R₀ = ρ(K)` and `R_e` is monotone and positively homogeneous on `[0, 1]`
(`effectiveReproductionNumber_basic`).

`K` is **diagonally symmetrizable** when `d_i K_{ij} = d_j K_{ji}` for some positive `d`
(equivalently `Diag(d) K` is symmetric); such a `K` has real spectrum. The source's main
theorem (`convexity_and_concavity_in_vaccination_strategy`): if every eigenvalue of a
diagonally symmetrizable `K ≥ 0` is nonnegative, `R_e` is convex on `[0, 1]^ι`; if `R₀` is a
simple eigenvalue and every other eigenvalue is nonpositive, `R_e` is concave there.

Stating notes. The source states the hypotheses through the sorted real eigenvalues
`λ₁ ≥ ⋯ ≥ λ_N` of `K`, with `λ₁ = R₀`; this file states the same two conditions directly
through `spectrum ℝ K`, which `K`'s diagonal symmetrizability makes exactly the (real)
eigenvalues, and through `R₀ = R_e 1`, so no sorted sequence or auxiliary Perron–Frobenius
fact is needed. "`R₀` simple" is the root `R_e 1` of `K`'s characteristic polynomial having
multiplicity `1`.

Not stated here: the source's operator-theoretic generalization to a positive compact
diagonally symmetrizable operator `T` on `L^p(μ)` (Definition 4.2, counting eigenvalues with
algebraic multiplicity by sign), its invariance statements
`R_e[M_hT] = R_e[TM_h]` and `R_e[M_hTM_{1/h}] = R_e[T]`, and its reducibility formula
`R_e[T] = max_i R_e[T_i]`.

Source: Jean-François Delmas, Dylan Dronnier and Pierre-André Zitt, "The effective
reproduction number: convexity, concavity and invariance", arXiv:2211.11862 (2022),
Theorems 1.1 and 1.2 (stated as Theorems 4.1 and 4.10), Proposition 2.3,
https://doi.org/10.48550/arXiv.2211.11862. Published version: Journal of the European
Mathematical Society 27 (2024) 3249-3274, https://doi.org/10.4171/jems/1431.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

namespace WantedExt.Biology.Epidemiology.EffectiveReproductionNumberConvexityWanted

open Set

/-- `K` is **diagonally symmetrizable**: `d_i K_{ij} = d_j K_{ji}` for some positive weights
`d` (equivalently, `Matrix.diagonal d * K` is symmetric). -/
def IsDiagSymmetrizable {ι : Type*} (K : Matrix ι ι ℝ) : Prop :=
  ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ ∀ i j, d i * K i j = d j * K j i

/-- The **effective reproduction number** `R_e(η) = ρ(K Diag(η))`, the spectral radius of `K`
composed with the diagonal matrix of the vaccination strategy `η`. -/
noncomputable def Re {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (η : ι → ℝ) : ℝ :=
  (spectralRadius ℂ ((K * Matrix.diagonal η).map (algebraMap ℝ ℂ))).toReal

/-- The box `[0, 1]^ι` of admissible vaccination strategies. -/
def strategyBox (ι : Type*) : Set (ι → ℝ) := {η | ∀ i, η i ∈ Icc (0 : ℝ) 1}

/-- **Basic properties of the effective reproduction number.** `R_e(0) = 0`; `R_e(1) = ρ(K)`,
the basic reproduction number with no vaccination; `R_e` is monotone on `[0, 1]^ι`; and `R_e`
is positively homogeneous: `R_e(λη) = λ R_e(η)` for `λ ∈ [0, 1]`.

Source: Delmas, Dronnier and Zitt, arXiv:2211.11862, Section 1 (Setting), Proposition 2.3. -/
theorem_wanted effectiveReproductionNumber_basic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (hK : ∀ i j, 0 ≤ K i j) :
    Re K 0 = 0 ∧
    Re K 1 = (spectralRadius ℂ (K.map (algebraMap ℝ ℂ))).toReal ∧
    (∀ η ζ : ι → ℝ, η ∈ strategyBox ι → ζ ∈ strategyBox ι → (∀ i, η i ≤ ζ i) →
      Re K η ≤ Re K ζ) ∧
    (∀ η : ι → ℝ, η ∈ strategyBox ι → ∀ lam : ℝ, lam ∈ Icc (0 : ℝ) 1 →
      Re K (lam • η) = lam * Re K η)

/-- **Convexity and concavity of the effective reproduction number in the vaccination
strategy** (Delmas, Dronnier and Zitt, arXiv:2211.11862, Theorems 1.1 and 1.2, stated as
Theorems 4.1 and 4.10). Let `K ≥ 0` be diagonally symmetrizable, so its spectrum `spectrum ℝ K`
is exactly its (real) eigenvalues and `R₀ = R_e(1)` is one of them.

(1) If every eigenvalue of `K` is nonnegative, `R_e` is convex on `[0, 1]^ι`.
(2) If `R₀` is a simple eigenvalue of `K` (multiplicity `1` in the characteristic polynomial)
and every other eigenvalue is nonpositive, `R_e` is concave on `[0, 1]^ι`.

Source: Delmas, Dronnier and Zitt, arXiv:2211.11862, Theorems 4.1 and 4.10 (published as
Theorems 1.1 and 1.2), https://doi.org/10.48550/arXiv.2211.11862. -/
theorem_wanted convexity_and_concavity_in_vaccination_strategy
    {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hSym : IsDiagSymmetrizable K) :
    ((∀ μ ∈ spectrum ℝ K, 0 ≤ μ) → ConvexOn ℝ (strategyBox ι) (Re K)) ∧
    (((Matrix.charpoly K).rootMultiplicity (Re K 1) = 1 ∧
        ∀ μ ∈ spectrum ℝ K, μ ≠ Re K 1 → μ ≤ 0) →
      ConcaveOn ℝ (strategyBox ι) (Re K))

end WantedExt.Biology.Epidemiology.EffectiveReproductionNumberConvexityWanted
