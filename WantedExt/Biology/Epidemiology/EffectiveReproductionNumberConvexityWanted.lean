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

`K` is **diagonally symmetrizable** when `d_i K_{ij} = d_j K_{ji}` for some positive `d`
(equivalently `Diag(d) K` is symmetric); such a `K` has real spectrum. The source's main
theorem (`convexity_and_concavity_in_vaccination_strategy`, Theorem 4.1): if every eigenvalue
of a diagonally symmetrizable `K ≥ 0` is nonnegative, `R_e` is convex on `[0, 1]^ι`; if
`R₀ = R_e(1)` is a simple eigenvalue and every other eigenvalue is nonpositive, `R_e` is
concave there.

Stating notes. The source states the hypotheses through the sorted real eigenvalues
`λ₁ ≥ ⋯ ≥ λ_N` of `K` (Theorem 1.1, with `λ₁ = R₀`); this file states Theorem 4.1 directly
instead, through `spectrum ℝ K` (which `K`'s diagonal symmetrizability makes exactly the real
eigenvalues) and through `R₀ = R_e 1`, so no sorted sequence or auxiliary Perron–Frobenius fact
about `λ₁ = R₀` is needed. "`R₀` simple" is the root `R_e 1` of `K`'s characteristic polynomial
having multiplicity `1`. The two forms agree except at `K = 0` on at least two groups, where
`R_e` is identically `0` and both conclusions hold trivially (Theorem 1.1's `λ₂ = 0 ≤ 0` holds
although `R₀ = λ₁` is not simple there).

The page `graph/roadmap/Biology/epidemiology/epidemic-games/vaccination-strategies-and-
epidemic-games/effective-reproduction-number-as-a-function-of-vaccination/convexity-and-
concavity-of-the-effective-reproduction-number.md` bundles three results of the source into
one; this file states only the first (page problem
[#40564](https://github.com/facebookresearch/atlas-lean/issues/40564)):

- the matrix theorem above (stated here);
- the page's basic properties of `R_e` (Proposition 2.3: boundary values, monotonicity,
  positive homogeneity), not stated here;
- the operator-theoretic generalization to a positive compact diagonally symmetrizable
  operator `T` on `L^p(μ)` (Theorem 1.2/4.10, Definition 4.2, counting eigenvalues with
  algebraic multiplicity by sign), not stated here;
- the invariance statements `R_e[M_hT] = R_e[TM_h]` and `R_e[M_hTM_{1/h}] = R_e[T]`, and the
  reducibility formula `R_e[T] = max_i R_e[T_i]` (Section 3, Corollaries 4.8/5.4), not stated
  here.

Source: Jean-François Delmas, Dylan Dronnier and Pierre-André Zitt, "The effective
reproduction number: convexity, concavity and invariance", arXiv:2211.11862 (2022),
Theorem 1.1 (stated as Theorem 4.1), https://doi.org/10.48550/arXiv.2211.11862.
Published version: Journal of the European Mathematical Society 27 (2024) 3249-3274,
https://doi.org/10.4171/jems/1431.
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

/-- `K` is **diagonally symmetrizable**: `d_i K_{ij} = d_j K_{ji}` for some positive weights
`d` (equivalently, `Matrix.diagonal d * K` is symmetric). -/
def IsDiagSymmetrizable {ι : Type*} (K : Matrix ι ι ℝ) : Prop :=
  ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ ∀ i j, d i * K i j = d j * K j i

/-- The **effective reproduction number** `R_e(η) = ρ(K Diag(η))`, the spectral radius of `K`
composed with the diagonal matrix of the vaccination strategy `η`. -/
noncomputable def Re {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (η : ι → ℝ) : ℝ :=
  (spectralRadius ℂ ((K * Matrix.diagonal η).map (algebraMap ℝ ℂ))).toReal

/-- **Convexity and concavity of the effective reproduction number in the vaccination
strategy** (Delmas, Dronnier and Zitt, arXiv:2211.11862, Theorem 4.1, restated in the
introduction as Theorem 1.1). Let `K ≥ 0` be diagonally symmetrizable, so its spectrum
`spectrum ℝ K` is exactly its (real) eigenvalues and `R₀ = R_e(1)` is one of them (for `ι`
nonempty).

(1) If every eigenvalue of `K` is nonnegative, `R_e` is convex on `[0, 1]^ι`.
(2) If `R₀` is a simple eigenvalue of `K` (multiplicity `1` in the characteristic polynomial)
and every other eigenvalue is nonpositive, `R_e` is concave on `[0, 1]^ι`.

Source: Delmas, Dronnier and Zitt, arXiv:2211.11862, Theorem 4.1, restated in the introduction
as Theorem 1.1, https://doi.org/10.48550/arXiv.2211.11862. -/
theorem_wanted convexity_and_concavity_in_vaccination_strategy
    {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hSym : IsDiagSymmetrizable K) :
    ((∀ μ ∈ spectrum ℝ K, 0 ≤ μ) →
        ConvexOn ℝ (Set.Icc (0 : ι → ℝ) 1) (Re K)) ∧
    (((Matrix.charpoly K).rootMultiplicity (Re K 1) = 1 ∧
        ∀ μ ∈ spectrum ℝ K, μ ≠ Re K 1 → μ ≤ 0) →
      ConcaveOn ℝ (Set.Icc (0 : ι → ℝ) 1) (Re K))

end WantedExt.Biology.Epidemiology.EffectiveReproductionNumberConvexityWanted
