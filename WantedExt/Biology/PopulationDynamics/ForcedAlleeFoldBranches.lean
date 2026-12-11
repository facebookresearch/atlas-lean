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

/-- **Regular representatives at a forced Allee fold.**
Assume a probability base and the solution cocycle for the Allee equation with forcing (3) or (4).
Assume `r > 0`, `0 < S < K`, and `κ ≥ 0`.
Put `b=(r/K²)((K-S)/2)²` and `γ=((K+S)/(K-S))²/9`. Assume `κ < b(1-γ)`.
Assume the critical parameter `c` lies in `[b(1-γ),b+1]`.
Assume that just below and at `c` the specified lower and upper graphs are invariant and extremal
among invariant graphs in the positive strip `[(K+S)/3,2(K+S)/3]`.
Assume they are uniformly separated a.e. for each nearby subcritical parameter.
Assume no invariant graph exists in the strip for parameters sufficiently close above `c`.
Assume the critical graphs agree a.e., or are strictly ordered a.e. and measurably pinched:
each positive gap tolerance is met on a set of positive measure.
Then there are regular extremal versions that agree a.e. with the respective sections at each
parameter in a left neighborhood including `c`, as in `SkewProduct.FoldBranches` at time one.
The target constructs these versions; it does not assume exponent signs or convergence.
Sources: Remo, Fuhrmann and Jäger, *On the effect of forcing on fold bifurcations and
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
