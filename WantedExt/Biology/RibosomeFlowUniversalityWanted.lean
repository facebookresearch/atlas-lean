/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Universality of the production rate in long random ribosome flow models
-/

@[expose] public section

namespace WantedExt.Biology.RibosomeFlowUniversalityWanted

open MeasureTheory ProbabilityTheory Filter Topology

/-- The ribosome flow model matrix `Tₙ`: the `(n+2)×(n+2)` symmetric tridiagonal
matrix with zero diagonal and off-diagonal entries `(lam i) ^ (-1/2)`, for
`i = 0, …, n`, on both the superdiagonal and the subdiagonal. For positive
rates these entries are `λᵢ ^ (-1/2)`; the real power totalizes nonpositive
bases to zero. -/
noncomputable def ribosomeMatrix (lam : ℕ → ℝ) (n : ℕ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  fun i j =>
    if i.val + 1 = j.val then (lam i.val) ^ (-(1 / 2) : ℝ)
    else if j.val + 1 = i.val then (lam j.val) ^ (-(1 / 2) : ℝ)
    else 0

/-- The largest eigenvalue `λₘₐₓ(Tₙ)`, as the supremum of the Hermitian
eigenvalues of `ribosomeMatrix lam n`, and zero if the matrix is not Hermitian.
For positive rates the matrix is symmetric, and this is what the source calls the
Perron eigenvalue `σ`. -/
noncomputable def ribosomePerronRoot (lam : ℕ → ℝ) (n : ℕ) : ℝ := by
  classical
  exact if h : (ribosomeMatrix lam n).IsHermitian then
    Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ (n + 1)⟩, Finset.mem_univ _⟩ (fun i => h.eigenvalues i)
  else 0

/-- The steady-state protein production rate `Rₙ = σₙ⁻²` through the spectral
representation, where `σₙ` is `ribosomePerronRoot lam n`. Under the model's
hypotheses the source identifies this with `R = λₙeₙ` at the unique steady
state in `(0,1)ⁿ`. -/
noncomputable def ribosomeProductionRate (lam : ℕ → ℝ) (n : ℕ) : ℝ :=
  ribosomePerronRoot lam n ^ (-2 : ℤ)

/-- The essential supremum `‖X⁻¹ᐟ²‖∞` of the inverse square root under the rate
law. `ribosome_flow_universality` states that, for rates supported on `[δ,∞)` with
`δ > 0`, this equals `(essInf X)⁻¹ᐟ²`. -/
noncomputable def invSqrtEssSup (Xlaw : Measure ℝ) : ℝ :=
  essSup (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) Xlaw

/-- The level probability `a(ε) = P(X⁻¹ᐟ² ≥ ‖X⁻¹ᐟ²‖∞ - ε)` under the rate law. -/
noncomputable def essSupLevelProb (Xlaw : Measure ℝ) (ε : ℝ) : ℝ :=
  Xlaw.real {x : ℝ | invSqrtEssSup Xlaw - ε ≤ x ^ (-(1 / 2) : ℝ)}

/-- **Universality of the production rate in long random ribosome flow models.**
The rates `lam i` are i.i.d. copies of a random variable with law `Xlaw`
supported on `[δ,∞)` for some `δ > 0`. Almost surely, the largest eigenvalue
`λₘₐₓ(Tₙ)` tends to `2‖X⁻¹ᐟ²‖∞` and the production rate `Rₙ` tends to
`(2‖X⁻¹ᐟ²‖∞)⁻²` as `n → ∞`, so the limit sees the rate distribution only
through `‖X⁻¹ᐟ²‖∞`, which equals `(essInf X)⁻¹ᐟ²`. Moreover `a(ε) ∈ (0,1]`
for every `ε > 0`. Finally, as in Theorem 2, for strictly increasing sequences of
positive integers `(nᵢ)` and `(kᵢ)` with `kᵢ < nᵢ` and a decreasing sequence
`εᵢ > 0` tending to `0`, there is `C > 0` such that for all sufficiently large `i`
both sides of `(2‖X⁻¹ᐟ²‖∞)⁻² ≤ R_{nᵢ} ≤ (2‖X⁻¹ᐟ²‖∞)⁻²(1 + C(εᵢ + kᵢ⁻²))` hold with
probability at least `1 - exp(-⌊(nᵢ-1)/kᵢ⌋·a(εᵢ)^{kᵢ})`.

The measurability of each `lam i` and `0 < kᵢ` are supplied hypotheses: the page
calls each rate a random variable and the bound needs `kᵢ ≥ 1`. The source's
`O(εᵢ + kᵢ⁻²)` is rendered as the existential constant `C` for the given
sequences, eventually in `i`.

Source: M. Margaliot, W. Huleihel, T. Tuller, "Variability in mRNA translation:
a random matrix theory approach", Scientific Reports 11 (2021), 5300,
"The ribosome flow model" (Eqs. 1-5), "Main results" (Theorems 1-2, Eqs. 6-8)
and proofs (Propositions 1-2), https://doi.org/10.1038/s41598-021-84738-0. -/
theorem_wanted ribosome_flow_universality
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Xlaw : Measure ℝ) [IsProbabilityMeasure Xlaw]
    (δ : ℝ) (hδ : 0 < δ)
    (hsupp : ∀ᵐ x ∂Xlaw, δ ≤ x)
    (lam : ℕ → Ω → ℝ)
    (hmeas : ∀ i, Measurable (lam i))
    (hlaw : ∀ i, HasLaw (lam i) Xlaw P)
    (hind : iIndepFun lam P) :
    (∀ᵐ ω ∂P, Tendsto (fun n => ribosomePerronRoot (fun i => lam i ω) n) atTop
      (𝓝 (2 * invSqrtEssSup Xlaw))) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n => ribosomeProductionRate (fun i => lam i ω) n) atTop
      (𝓝 ((2 * invSqrtEssSup Xlaw) ^ (-2 : ℤ)))) ∧
    (invSqrtEssSup Xlaw = (essInf (fun x : ℝ => x) Xlaw) ^ (-(1 / 2) : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → 0 < essSupLevelProb Xlaw ε ∧ essSupLevelProb Xlaw ε ≤ 1) ∧
    ∀ (ns ks : ℕ → ℕ) (εs : ℕ → ℝ), StrictMono ns → StrictMono ks →
      (∀ i, 0 < ks i) → (∀ i, ks i < ns i) → Antitone εs → (∀ i, 0 < εs i) →
      Tendsto εs atTop (𝓝 0) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
        1 - Real.exp (-(((ns i - 1) / ks i : ℕ) : ℝ) * essSupLevelProb Xlaw (εs i) ^ ks i) ≤
          P.real {ω | (2 * invSqrtEssSup Xlaw) ^ (-2 : ℤ) ≤
            ribosomeProductionRate (fun j => lam j ω) (ns i) ∧
            ribosomeProductionRate (fun j => lam j ω) (ns i) ≤
            (2 * invSqrtEssSup Xlaw) ^ (-2 : ℤ) *
              (1 + C * (εs i + (ks i : ℝ) ^ (-2 : ℤ)))}

end WantedExt.Biology.RibosomeFlowUniversalityWanted
