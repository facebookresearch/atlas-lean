/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Privacy.Renyi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Rényi differential privacy of the Gaussian mechanism

`gaussianMechanism_renyiDifferentiallyPrivate`: adding `N(0, σ²)` noise, `σ ≠ 0`, to a real
query of sensitivity at most `Δ` is `(α, α Δ² / (2 σ²))`-Rényi differentially private at every
order `α > 1` (Mironov, *Rényi Differential Privacy*, IEEE CSF 2017, arXiv:1702.07476v3,
Corollary 3, there for `Δ = 1`). The proof applies `renyiDiv_gaussianReal_le`, the bound
`α Δ² / (2 v)` on the Rényi divergence between real Gaussians of a common variance `v` whose
means differ by at most `Δ` (from Proposition 7), to each pair of neighbours, with `v = σ²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Cslib.Crypto.Privacy


/-- **Rényi differential privacy of the Gaussian mechanism** (Mironov, *Rényi Differential
Privacy*, IEEE CSF 2017, arXiv:1702.07476v3, Corollary 3, there for sensitivity `1`). Let
`f : X → ℝ` have sensitivity at most `Δ`, i.e. `|f x - f y| ≤ Δ` whenever `Adj x y`, and let
`σ ≠ 0`. Releasing `f x + Z` with `Z ∼ N(0, σ ^ 2)`, whose law is
`gaussianReal (f x) (σ ^ 2).toNNReal`, is `(α, α Δ² / (2 σ²))`-Rényi differentially private at
every order `α > 1`. -/
theorem gaussianMechanism_renyiDifferentiallyPrivate {X : Type*} {Adj : X → X → Prop}
    {f : X → ℝ} {Δ σ α : ℝ} (hσ : σ ≠ 0)
    (hα : 1 < α) (hf : ∀ ⦃x y⦄, Adj x y → |f x - f y| ≤ Δ) :
    RenyiDifferentiallyPrivate Adj (fun x ↦ gaussianReal (f x) (σ ^ 2).toNNReal) α
      (α * Δ ^ 2 / (2 * σ ^ 2)) := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := by simpa [Real.toNNReal_eq_zero] using hσ
  have hα0 : 0 < α := by linarith
  refine ⟨by positivity, hα, fun x y hxy ↦ ?_⟩
  have h := MathlibExt.InformationTheory.RenyiDivergence.renyiDiv_gaussianReal_le (f x) (f y) hv
    hα (hf hxy)
  rwa [Real.coe_toNNReal _ (sq_nonneg σ)] at h

end Cslib.Crypto.Privacy
