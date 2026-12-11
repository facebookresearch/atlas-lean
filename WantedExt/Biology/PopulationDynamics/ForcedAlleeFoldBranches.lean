/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.ForcedAlleeLyapunovGap

/-!
# Construction of regular representatives at a forced Allee fold

This is the saddle-node input, not a postulate of either exponent sign or of convergence at the
fold. Given a fold in the stated parameter window, it asks for compatible versions of its two
extremal invariant sections. The limit and sign calculation for such versions, including
transfer back to the original representatives, is `ForcedAllee.System.lyapunovGap`.
-/

@[expose] public section

open Filter MeasureTheory Set SkewProduct Topology

namespace ForcedAllee

/-- **Regular branches at a forced Allee fold.** On a probability base take the Allee solution
 cocycle for either forcing (3) or (4), with `r > 0`, `0 < S < K`, `κ ≥ 0`, and
 `κ < b(1-γ)`, where `b=(r/K²)((K-S)/2)²` and `γ=((K+S)/(K-S))²/9`. Suppose a fold occurs
 at `c ∈ [b(1-γ),b+1]` in the closed positive strip `[(K+S)/3,2(K+S)/3]`: the two specified
 sections are invariant and extremal just below and at `c`, uniformly separated a.e. for each
 nearby subcritical parameter, and there is no invariant graph just above `c`. At the critical
 parameter they either agree a.e. or are strictly ordered a.e. and measurably pinched (each
 positive gap tolerance is met on a set of positive measure). Then the sections have versions
 agreeing a.e. parameter by parameter on a left neighborhood including `c`, with the order,
 regularity, invariance and domination properties of `SkewProduct.FoldBranches` at time one.
 This construction is the deferred input, not the exponent comparison or its limits.
Sources: Remo, Fuhrmann and Jäger, *On the effect of forcing of fold bifurcations and
 early-warning signals in population dynamics*, (2)–(9), §§2.1–2.4 and proof of Theorem 4.1,
 arXiv:1904.06507v2; Nonlinearity 35 (2022), 6485–6527, doi:10.1088/1361-6544/ac98ee. -/
theorem_wanted System.exists_regular_fold_representatives {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r K S κ c : ℝ} (M : System Ω μ r K S κ)
    (lo hi : ℝ → Ω → ℝ) (hr : 0 < r) (hS : 0 < S) (hK : S < K) (hκ : 0 ≤ κ) :
    let b := r / K ^ 2 * ((K - S) / 2) ^ 2
    let γ := (1 / 9 : ℝ) * ((K + S) / (K - S)) ^ 2
    let I := fun _ : Ω ↦ Icc ((K + S) / 3) (2 * (K + S) / 3)
    κ < b * (1 - γ) → c ∈ Icc (b * (1 - γ)) (b + 1) →
    (∀ᶠ β in 𝓝[≤] c, IsInvariantGraphIn μ M.base (M.fibre β) I (lo β) ∧
      IsInvariantGraphIn μ M.base (M.fibre β) I (hi β) ∧
      ∀ ψ, IsInvariantGraphIn μ M.base (M.fibre β) I ψ →
        ∀ᵐ θ ∂μ, lo β θ ≤ ψ θ ∧ ψ θ ≤ hi β θ) →
    (∀ᶠ β in 𝓝[<] c, ∃ δ > (0 : ℝ), ∀ᵐ θ ∂μ, lo β θ + δ ≤ hi β θ) →
    (∀ᶠ β in 𝓝[>] c, ¬ ∃ ψ, IsInvariantGraphIn μ M.base (M.fibre β) I ψ) →
    (lo c =ᵐ[μ] hi c ∨ ((∀ᵐ θ ∂μ, lo c θ < hi c θ) ∧
      ∀ ε > (0 : ℝ), 0 < μ {θ | hi c θ - lo c θ < ε})) →
    ∃ l u, FoldBranches μ M.base M.fibre 1 I c l u ∧
      ∀ᶠ β in 𝓝[≤] c, l β =ᵐ[μ] lo β ∧ u β =ᵐ[μ] hi β

end ForcedAllee
