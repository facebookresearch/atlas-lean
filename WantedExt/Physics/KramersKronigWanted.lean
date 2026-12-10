/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Holder

/-! # The Kramers–Kronig dispersion relations -/

open MeasureTheory Filter Topology

namespace WantedExt.Physics

/-- **Kramers–Kronig dispersion relations.** Let `χ : ℂ → ℂ` be holomorphic on the open
upper half-plane, continuous on its closure, and satisfy crossing symmetry
`χ (-conj ω) = conj (χ ω)` on the closed upper half-plane, power-law decay
`‖χ ω‖ ≤ C * (1 + ‖ω‖) ^ (-α)` there for some `C > 0` and `α > 0`, and local Hölder
continuity of its real-line restriction near every real point, with an exponent
`β ∈ (0, 1]` that may depend on the point.

Then at every real frequency `ω`, the real and imaginary parts of `χ` form a
Hilbert-transform pair: the full-line Cauchy principal-value integrals converge with
`Re χ(ω) = (1/π) P.V. ∫ Im χ(ω')/(ω'-ω) dω'` and
`Im χ(ω) = -(1/π) P.V. ∫ Re χ(ω')/(ω'-ω) dω'`, and the half-line form
`Re χ(ω) = (2/π) P.V. ∫₀^∞ ω' Im χ(ω')/(ω'²-ω²) dω'` holds. For `ω ≠ 0` the half-line
form `Im χ(ω) = -(2ω/π) P.V. ∫₀^∞ Re χ(ω')/(ω'²-ω²) dω'` also holds. Each principal
value is the joint limit as the excluded radius `ε → 0⁺` and the truncation `R → ∞`;
the half-line integrals exclude `(|ω|-ε, |ω|+ε)` from `[0, R]`, which at `ω = 0` is the
improper integral over `[ε, R]`.

In particular, in a passive medium (`Im χ(ω') ≥ 0` for `ω' > 0`), if `Im χ(ω')/ω'` is
integrable near `0`, then `χ(0) = (2/π) ∫₀^∞ Im χ(ω')/ω' dω' ≥ 0` as a real number.

Sources: R. de L. Kronig, "On the theory of dispersion of X-rays", Journal of the Optical
Society of America 12, 547–557 (1926); H. A. Kramers, "La diffusion de la lumière par les
atomes", Atti del Congresso Internazionale dei Fisici 2, 545–557 (1927); J. D. Jackson,
Classical Electrodynamics, 3rd ed. (Wiley, 1999), Section 7.10, Eqs. (7.116)–(7.120),
pp. 333–335. -/
public theorem_wanted kramers_kronig {χ : ℂ → ℂ}
    (h_holo : DifferentiableOn ℂ χ {ω : ℂ | 0 < ω.im})
    (h_cont : ContinuousOn χ {ω : ℂ | 0 ≤ ω.im})
    (h_cross : ∀ ω : ℂ, 0 ≤ ω.im → χ (-star ω) = star (χ ω))
    (h_decay : ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ ω : ℂ, 0 ≤ ω.im → ‖χ ω‖ ≤ C * (1 + ‖ω‖) ^ (-α))
    (h_holder : ∀ ω₀ : ℝ, ∃ β L : NNReal, ∃ δ : ℝ, 0 < β ∧ β ≤ 1 ∧ 0 < δ ∧
      HolderOnWith L β (fun x : ℝ => χ (x : ℂ)) (Set.Ioo (ω₀ - δ) (ω₀ + δ))) :
    (∀ ω : ℝ,
      Filter.Tendsto
        (fun p : ℝ × ℝ =>
          (∫ x in (-p.2)..(ω - p.1), (χ (x : ℂ)).im / (x - ω)) +
          (∫ x in (ω + p.1)..p.2, (χ (x : ℂ)).im / (x - ω)))
        (𝓝[>] 0 ×ˢ Filter.atTop) (𝓝 (Real.pi * (χ (ω : ℂ)).re)) ∧
      Filter.Tendsto
        (fun p : ℝ × ℝ =>
          ∫ x in (Set.Icc 0 p.2 \ Set.Ioo (|ω| - p.1) (|ω| + p.1)),
            (x * (χ (x : ℂ)).im / (x ^ 2 - ω ^ 2)))
        (𝓝[>] 0 ×ˢ Filter.atTop) (𝓝 (Real.pi / 2 * (χ (ω : ℂ)).re)) ∧
      Filter.Tendsto
        (fun p : ℝ × ℝ =>
          (∫ x in (-p.2)..(ω - p.1), (χ (x : ℂ)).re / (x - ω)) +
          (∫ x in (ω + p.1)..p.2, (χ (x : ℂ)).re / (x - ω)))
        (𝓝[>] 0 ×ˢ Filter.atTop) (𝓝 (-Real.pi * (χ (ω : ℂ)).im))) ∧
    (∀ ω : ℝ, ω ≠ 0 →
      Filter.Tendsto
        (fun p : ℝ × ℝ =>
          ∫ x in (Set.Icc 0 p.2 \ Set.Ioo (|ω| - p.1) (|ω| + p.1)),
            ((χ (x : ℂ)).re / (x ^ 2 - ω ^ 2)))
        (𝓝[>] 0 ×ˢ Filter.atTop) (𝓝 (-Real.pi * (χ (ω : ℂ)).im / (2 * ω)))) ∧
    (((∀ ω' : ℝ, 0 < ω' → 0 ≤ (χ (ω' : ℂ)).im) ∧
      (∃ δ : ℝ, 0 < δ ∧
        IntegrableOn (fun x : ℝ => (χ (x : ℂ)).im / x) (Set.Ioo 0 δ))) →
      (χ 0 = ((2 / Real.pi * ∫ x in Set.Ioi (0 : ℝ), (χ (x : ℂ)).im / x : ℝ) : ℂ)) ∧
      (0 ≤ 2 / Real.pi * ∫ x in Set.Ioi (0 : ℝ), (χ (x : ℂ)).im / x))

end WantedExt.Physics
