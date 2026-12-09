/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace WantedExt.Economics.GranularResidualWanted

open scoped InnerProductSpace

noncomputable def meanShare (K N : ℕ) (hKN : K ≤ N) (s : Fin N → ℝ) : ℝ :=
  (∑ i : Fin K, s (Fin.castLE hKN i)) / (K : ℝ)

noncomputable def granularWeights (K N : ℕ) (hKN : K ≤ N) (s : Fin N → ℝ) :
    Fin K → ℝ :=
  fun i => (s (Fin.castLE hKN i) - meanShare K N hKN s) /
    (∑ j : Fin K, s (Fin.castLE hKN j))

noncomputable def residCorr (K N : ℕ) (hKN : K ≤ N) (s : Fin N → ℝ) (γ σ2 : ℝ)
    (w : Fin K → ℝ) : ℝ :=
  (γ * σ2 * (∑ i : Fin K, s (Fin.castLE hKN i) * w i)) /
    Real.sqrt ((γ ^ 2 * σ2 * (∑ i : Fin K, (w i) ^ 2)) *
      (σ2 * (∑ i : Fin N, (s i) ^ 2)))

noncomputable def growthVec {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Ahat : Fin N → E) (f : E) (γ : ℝ)
    (i : Fin N) : E :=
  f + γ • Ahat i

noncomputable def tfpGrowth {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Fin N → ℝ) (Ahat : Fin N → E) : E :=
  ∑ i : Fin N, s i • Ahat i

noncomputable def resid {N K : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hKN : K ≤ N) (g : Fin N → E)
    (w : Fin K → ℝ) : E :=
  ∑ i : Fin K, w i • g (Fin.castLE hKN i)

noncomputable def modelCorr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X Y : E) : ℝ :=
  ⟪X, Y⟫_ℝ / (‖X‖ * ‖Y‖)

noncomputable def meanGrowth {N K : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hKN : K ≤ N) (g : Fin N → E) : E :=
  (K : ℝ)⁻¹ • ∑ i : Fin K, g (Fin.castLE hKN i)

noncomputable def granularResidual {N K : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hKN : K ≤ N) (S : Fin N → ℝ)
    (g : Fin N → E) : E :=
  (∑ i : Fin K, S (Fin.castLE hKN i))⁻¹ •
    ∑ i : Fin K, S (Fin.castLE hKN i) •
      (g (Fin.castLE hKN i) - meanGrowth hKN g)

/-- **The granular residual maximizes correlation with TFP.**
Consider `N` firms with previous-year sales `S i`, total sales `Y > 0`, and shares
`s i = S i / Y > 0`. Productivity growth is `g i = f + γ • Â i` with `γ > 0`,
a common factor `f`, and firm shocks `Â i` in a real inner product space `E`,
pairwise orthogonal (`⟪Â i, Â j⟫ = 0` for `i ≠ j`, uncorrelated) with common
variance `⟪Â i, Â i⟫ = σ2 > 0`. TFP growth is `Λ̂ = ∑ i, s i • Â i`. For the
`K ≤ N` largest firms, a residual is `Γ' w = ∑ i, w i • g i` with weights summing
to zero, not all zero; the granular residual is
`Γ = (∑ i, S i)⁻¹ • ∑ i, S i • (g i - ḡ)` with `ḡ = K⁻¹ • ∑ i, g i`.
Correlation is the inner-product correlation
`corr X Y = ⟪X, Y⟫ / (‖X‖ * ‖Y‖)`. Assume the top-`K` shares are not all equal.
Then the granular weights `(s i - s̄) / ∑ s` sum to zero and are nonzero,
`Γ` equals `∑ i, granularWeights i • g i`, the closed form `residCorr` equals
`corr Λ̂ (Γ' w)` for every admissible `w`, and among all such residuals the
correlation is maximized exactly by the positive multiples of `Γ`: every
admissible `w` has correlation at most that of `Γ`, with equality if and only
if `w = c • granularWeights` for some `c > 0`. Following the page, only positive
multiples attain the maximum (negative multiples attain the minimum).

`0 < K` is the source's implicit setup (sums over `K` firms and division by `K`
need `K ≥ 1`); the ordering of the top `K` firms does not enter the conclusion.
Since `s i = S i / Y`, the weights `(S i - S̄) / ∑ S` of `Γ` equal the stated
`granularWeights`, a positive multiple of `s - s̄`.

Source: X. Gabaix, "The granular origins of aggregate fluctuations",
Econometrica 79(3):733–772, 2011, https://doi.org/10.3982/ECTA8769: Section 4.1,
equations (35)–(39) and Definition 1; Appendix B, Lemma 1. Locators are to NBER
Working Paper 15286 (August 2009), with page numbers as printed: pages 16–17 and
37–38. -/
theorem_wanted granularResidual_maximizesCorrelation
    {N K : ℕ} (hK : 0 < K) (hKN : K ≤ N)
    (s : Fin N → ℝ) (hs : ∀ i, 0 < s i)
    (S : Fin N → ℝ) (Y : ℝ) (hY : 0 < Y) (hsSY : ∀ i, s i = S i / Y)
    (hne : ∃ i j : Fin K, s (Fin.castLE hKN i) ≠ s (Fin.castLE hKN j))
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ahat : Fin N → E) (σ2 : ℝ) (hσ2 : 0 < σ2)
    (horth : ∀ i j, i ≠ j → ⟪Ahat i, Ahat j⟫_ℝ = 0)
    (hvar : ∀ i, ⟪Ahat i, Ahat i⟫_ℝ = σ2)
    (f : E) (γ : ℝ) (hγ : 0 < γ) :
    (∑ i : Fin K, granularWeights K N hKN s i) = 0 ∧
      (granularWeights K N hKN s ≠ 0) ∧
      (granularResidual hKN S (growthVec Ahat f γ) =
        ∑ i : Fin K, granularWeights K N hKN s i •
          growthVec Ahat f γ (Fin.castLE hKN i)) ∧
      (∀ w : Fin K → ℝ, (∑ i : Fin K, w i) = 0 → w ≠ 0 →
        modelCorr (tfpGrowth s Ahat) (resid hKN (growthVec Ahat f γ) w) =
          residCorr K N hKN s γ σ2 w) ∧
      ∀ w : Fin K → ℝ, (∑ i : Fin K, w i) = 0 → w ≠ 0 →
        modelCorr (tfpGrowth s Ahat) (resid hKN (growthVec Ahat f γ) w) ≤
          modelCorr (tfpGrowth s Ahat)
            (granularResidual hKN S (growthVec Ahat f γ)) ∧
          (modelCorr (tfpGrowth s Ahat) (resid hKN (growthVec Ahat f γ) w) =
            modelCorr (tfpGrowth s Ahat)
              (granularResidual hKN S (growthVec Ahat f γ)) ↔
            ∃ c : ℝ, 0 < c ∧ w = c • granularWeights K N hKN s)

end WantedExt.Economics.GranularResidualWanted
