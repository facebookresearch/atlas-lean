/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.AdaptiveContactRateSIR

/-!
# Singular perturbation of the adaptive-contact-rate SIR model

Al-Radhawi, Sadeghi and Sontag's slow-fast decomposition of the SIR model with an adaptively
regulated contact rate (`Domains.Biology.Epidemiology.AdaptiveContactRateSIR`): on a finite
slow-time window on which the endemic quasi-steady state of the reduced model exists and is
exponentially stable, the full model stays within `O(ε)` of the reduced slow flow and, after an
initial layer, of the quasi-steady state it tracks.

## References

* M. A. Al-Radhawi, M. Sadeghi and E. D. Sontag, *Long-term regulation of prolonged epidemic
  outbreaks in large populations via adaptive control: a singular perturbation approach*, IEEE
  Control Systems Letters 6 (2022), 578–583, <https://doi.org/10.1109/lcsys.2021.3083983>;
  arXiv:2103.08488v2, Section III.C.
* H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall (2002), §11.1, Theorem 11.1.
-/

namespace Domains.Biology.Epidemiology.AdaptiveContactRateSIRWanted

open Set Real
open Domains.Biology.Epidemiology.AdaptiveContactRateSIR

/-- **Tikhonov approximation of the adaptive-contact-rate SIR model on a finite window.** Let
`c, γ, α, u > 0`, let `g : ℝ → ℝ` be `C¹` and strictly increasing on `ℝ`, and let `h : ℝ → ℝ` be
`C¹` and strictly decreasing on `[0, ∞)`. Let `T > 0` and let `S̄` solve the reduced slow equation
`S̄' = -c β_e S̄ I_e` on `[0, T]` (derivatives within `[0, T]`), where at `cs = c S̄`,
`β_e = γ / cs` and `I_e = h⁻¹(g(γ / cs)) / u` (`endemicInfected`), and suppose that for every
`τ ∈ [0, T]`: `S̄(τ) > 0`, (A4) holds at `cs = c S̄(τ)` (`g(γ / cs)` lies in the interior of
`h '' [0, ∞)`), `g'(γ / cs) > 0` and `h'(u I_e) < 0`. Then for every `I₀ > 0` and `β₀` there are
`ε₀ > 0`, `C` and `κ > 0` such that for every `ε ∈ (0, ε₀)` the full model in slow time
(`IsFullSolution`, `S̃' = -c β S̃ I`, `ε I' = (c S̃ β - γ) I`, `ε β' = -α (g(β) - h(u I))`) has a
solution on `[0, T]` with initial state `(S̄(0), I₀, β₀)`, and every such solution satisfies, for
every `τ ∈ [0, T]`, `|S̃(τ) - S̄(τ)| ≤ C ε` and
`dist ((I(τ), β(τ)), (I_e, β_e)) ≤ C (e^{-κ τ / ε} + ε)` (maximum distance), with `(I_e, β_e)`
taken at `cs = c S̄(τ)`.

Source: Al-Radhawi, Sadeghi and Sontag, arXiv:2103.08488v2, Section III.C, Proposition 2 (from
Khalil, Nonlinear Systems, 3rd ed., Theorem 11.1, and Theorem 1), with the reduced slow
equation (9); the derivative conditions and the initial-layer term `C e^{-κ τ / ε}` are not
stated in the source. -/
public theorem_wanted tikhonov_approximation {g h : ℝ → ℝ} {c γ α u : ℝ} (hc : 0 < c)
    (hγ : 0 < γ) (hα : 0 < α) (hu : 0 < u) (hg : ContDiff ℝ 1 g) (hh : ContDiffOn ℝ 1 h (Ici 0))
    (hmono : StrictMono g) (hanti : StrictAntiOn h (Ici 0)) {T : ℝ} (hT : 0 < T) {Sbar : ℝ → ℝ}
    (hSbar : ∀ τ ∈ Icc 0 T, HasDerivWithinAt Sbar
      (-(c * (γ / (c * Sbar τ)) * Sbar τ * endemicInfected g h (c * Sbar τ) γ u)) (Icc 0 T) τ)
    (hpos : ∀ τ ∈ Icc 0 T, 0 < Sbar τ)
    (hA4 : ∀ τ ∈ Icc 0 T, g (γ / (c * Sbar τ)) ∈ interior (h '' Ici 0))
    (hg' : ∀ τ ∈ Icc 0 T, 0 < deriv g (γ / (c * Sbar τ)))
    (hh' : ∀ τ ∈ Icc 0 T, deriv h (u * endemicInfected g h (c * Sbar τ) γ u) < 0)
    {I₀ β₀ : ℝ} (hI₀ : 0 < I₀) :
    ∃ ε₀ > 0, ∃ C κ : ℝ, 0 < κ ∧ ∀ ε ∈ Ioo 0 ε₀,
      (∃ S I β : ℝ → ℝ, IsFullSolution g h c γ α u ε T S I β ∧ S 0 = Sbar 0 ∧ I 0 = I₀ ∧
        β 0 = β₀) ∧
      ∀ S I β : ℝ → ℝ, IsFullSolution g h c γ α u ε T S I β → S 0 = Sbar 0 → I 0 = I₀ →
        β 0 = β₀ → ∀ τ ∈ Icc 0 T, |S τ - Sbar τ| ≤ C * ε ∧
          dist (I τ, β τ) (endemicInfected g h (c * Sbar τ) γ u, γ / (c * Sbar τ)) ≤
            C * (exp (-(κ * τ / ε)) + ε)

end Domains.Biology.Epidemiology.AdaptiveContactRateSIRWanted
