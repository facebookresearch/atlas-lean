/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIRSDiseaseMortality

@[expose] public section

open Set Filter
open scoped Topology
open Domains.Biology.Epidemiology.SIRSDiseaseMortality

namespace WantedExt.Biology.SIRSDiseaseMortalityLyapunovWanted

/-- **Lyapunov function for the normalized SIRS model with disease mortality.**
For a nonnegative birth rate and `0 < δ < γ`, `δ < ω`, `σ < 𝓑`, the explicitly defined
endemic equilibrium is unique in `(0, 1] × [0, 1]`, has positive discriminant, and satisfies
`Î + R̂ ≤ 1`. Here `g = θ - ζ`, `σ = g + γ + ζ + δ`, `ω = g + ψ + ζ`,
`b = γ 𝓑 + ω (𝓑 - δ) + δ (𝓑 - σ)`, `Δ = b² - 4 δ ω (𝓑 - δ) (𝓑 - σ)`,
`Î = (b - √Δ) / (2 δ (𝓑 - δ))`, and `R̂ = (1 - σ / 𝓑) - (1 - δ / 𝓑) Î`.

For `β* = 𝓑` (the hypotheses imply `β* > δ`), let `a = 𝓑 / (γ + δ R̂)`.
The existing function `lyapunov` is `V(I, R) = I - Î + Î log (Î / I) + (a / 2) (R - R̂)²`.
Along solutions its derivative is `-(𝓑 - δ) (I - Î)² - a (ω - δ I) (R - R̂)²`,
which is nonpositive on the square and vanishes exactly at the endemic equilibrium.
The equilibrium is Lyapunov stable and attracts every solution starting in the square;
solutions exist from every such initial state. Derivatives are within `[0, ∞)`, including
the right derivative at zero. The square is not assumed forward invariant.

This statement reuses the model and the result `SIRSDiseaseMortality.lyapunov_function`.
The birth-rate condition is explicit because it ensures `σ > δ`, as used in the source's
Appendix. Forward existence and attraction from the whole square make the stability
conclusion precise using the invariant half-strip `(0, 1] × [0, ∞)`.

Source: J. Certório, N. C. Martins and R. J. La, *Epidemic Population Games With
Nonnegligible Disease Death Rate*, IEEE Control Systems Letters 6 (2022), 3229–3234,
doi:10.1109/lcsys.2022.3183477; arXiv:2204.00953, Sections III.A, III.C ((10)–(13)),
III.D (Remark 3, (14)–(15)), and the Appendix ((29)). -/
theorem_wanted lyapunov_function (P : Parameters) (hθ : 0 ≤ P.θ) (hδ : 0 < P.δ) (hδω : P.δ < P.ω)
    (hδγ : P.δ < P.γ) (𝓑 : ℝ) (hB : P.σ < 𝓑) :
    (0 < discriminant P 𝓑 ∧
      (0 < endemicI P 𝓑 ∧ endemicI P 𝓑 ≤ 1) ∧ (0 ≤ endemicR P 𝓑 ∧ endemicR P 𝓑 ≤ 1) ∧
      𝓑 - P.σ = 𝓑 * (endemicI P 𝓑 + endemicR P 𝓑) - P.δ * endemicI P 𝓑 ∧
      0 = P.γ * endemicI P 𝓑 - P.ω * endemicR P 𝓑 + P.δ * endemicR P 𝓑 * endemicI P 𝓑 ∧
      (∀ I R : ℝ, 0 < I → I ≤ 1 → 0 ≤ R → R ≤ 1 →
        𝓑 - P.σ = 𝓑 * (I + R) - P.δ * I → 0 = P.γ * I - P.ω * R + P.δ * R * I →
          I = endemicI P 𝓑 ∧ R = endemicR P 𝓑) ∧
      endemicI P 𝓑 + endemicR P 𝓑 ≤ 1) ∧
    (∀ I R : ℝ → ℝ, IsSolution P 𝓑 I R → ∀ t, 0 ≤ t → 0 < I t →
      HasDerivWithinAt (fun τ => lyapunov P 𝓑 (I τ) (R τ))
        (-(𝓑 - P.δ) * (I t - endemicI P 𝓑) ^ 2 -
          lyapunovWeight P 𝓑 * (P.ω - P.δ * I t) * (R t - endemicR P 𝓑) ^ 2) (Ici 0) t) ∧
    (∀ I R : ℝ, 0 < I → I ≤ 1 → 0 ≤ R → R ≤ 1 →
      -(𝓑 - P.δ) * (I - endemicI P 𝓑) ^ 2 -
          lyapunovWeight P 𝓑 * (P.ω - P.δ * I) * (R - endemicR P 𝓑) ^ 2 ≤ 0 ∧
        (-(𝓑 - P.δ) * (I - endemicI P 𝓑) ^ 2 -
            lyapunovWeight P 𝓑 * (P.ω - P.δ * I) * (R - endemicR P 𝓑) ^ 2 = 0 ↔
          I = endemicI P 𝓑 ∧ R = endemicR P 𝓑)) ∧
    (∀ I₀ R₀ : ℝ, 0 < I₀ → I₀ ≤ 1 → 0 ≤ R₀ → R₀ ≤ 1 →
      ∃ I R : ℝ → ℝ, IsSolution P 𝓑 I R ∧ I 0 = I₀ ∧ R 0 = R₀) ∧
    (∀ ε > 0, ∃ η > 0, ∀ I R : ℝ → ℝ, IsSolution P 𝓑 I R →
      dist (I 0, R 0) (endemicI P 𝓑, endemicR P 𝓑) < η →
        ∀ t, 0 ≤ t → dist (I t, R t) (endemicI P 𝓑, endemicR P 𝓑) < ε) ∧
    (∀ I R : ℝ → ℝ, IsSolution P 𝓑 I R → 0 < I 0 → I 0 ≤ 1 → 0 ≤ R 0 → R 0 ≤ 1 →
      Tendsto (fun t => (I t, R t)) atTop (𝓝 (endemicI P 𝓑, endemicR P 𝓑)))

end WantedExt.Biology.SIRSDiseaseMortalityLyapunovWanted
