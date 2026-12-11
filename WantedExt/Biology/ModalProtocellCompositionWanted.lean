/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.Extr
public import Domains.Biology.Dynamics.FastSlowProtocell

/-!
# Shadow of gene-level selection on modal protocell composition
-/

@[expose] public section

namespace WantedExt.Biology.ModalProtocellCompositionWanted

open Filter Set WantedExt.Biology.FastSlowProtocellWanted

/-- The closed-form modal-composition formula of the fast–slow model:
(λ - 2 * s - √((λ - 2 * s) ^ 2 - 4 * λ * η * (λ * (1 - η) - s * (θ + 1))))
/ (2 * λ * η) for η ≠ 0, the expression of Proposition 2.3, eq. (2.28), of Cooney, Rossine,
Morris and Levin, Bull. Math. Biol. 84 (2022) 109, and (λ - s * (θ + 1)) / (λ - 2 * s)
for η = 0, where the source prints 1 (the root of the linear case). That it is the unique maximizer
on [0, 1] of the steady density when λ * (1 - η) > s * (θ + 1) and θ ≥ 1 is the statement of
fastSlow_protocell_modalComposition. -/
noncomputable def fastSlowModalFormula (s η lam θ : ℝ) : ℝ :=
  if η = 0 then
    (lam - s * (θ + 1)) / (lam - 2 * s)
  else
    (lam - 2 * s - Real.sqrt ((lam - 2 * s) ^ 2 -
      4 * lam * η * (lam * (1 - η) - s * (θ + 1)))) / (2 * lam * η)

/-- **Shadow of gene-level selection on modal protocell composition.** For `s > 0`,
`η ∈ [0, 1]`, and `θ ≥ 1`, whenever `λ * (1 - η) > s * (θ + 1)`, the closed-form
composition is the unique maximizer on `[0, 1]` of the explicit steady density.
At `η = 0` its value is `(λ - s * (θ + 1)) / (λ - 2 * s)`, equal to `1` exactly
when `θ = 1`; this corrects the printed zero-complementarity claim in Proposition 2.3.
The unnormalized density retains the boundary mode at `θ = 1`.

For fixed `s`, `η < 1`, and `θ`, the threshold holds eventually as `λ → ∞`, and the
mode tends to `1` if `η < 1/2`, and to `1/η - 1` otherwise. At `η = 1` no finite
selection strength satisfies the threshold; only the algebraic formula has the
stated limiting value `0`. For `η > 1/2`, the unique collective fitness optimum
is `1/(2η)`, strictly greater than the limiting modal composition `1/η - 1`.

Source: Daniel B. Cooney, Fernando W. Rossine, Dylan H. Morris and Simon A. Levin,
"A PDE Model for Protocell Evolution and the Origin of Chromosomes via Multilevel
Selection", Bulletin of Mathematical Biology 84 (2022), 109, Proposition 2.3,
https://doi.org/10.1007/s11538-022-01062-y;
preprint arXiv:2109.09357, https://doi.org/10.48550/arXiv.2109.09357. -/
theorem_wanted fastSlow_protocell_modalComposition {s η θ : ℝ}
    (hs : 0 < s) (hη : η ∈ Icc (0 : ℝ) 1) (hθ : 1 ≤ θ) :
    (∀ lam : ℝ, s * (θ + 1) < lam * (1 - η) →
      fastSlowModalFormula s η lam θ ∈ Icc (0 : ℝ) 1 ∧
      IsMaxOn (protocellSteadyDensity s η lam θ) (Icc (0 : ℝ) 1)
        (fastSlowModalFormula s η lam θ) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        protocellSteadyDensity s η lam θ x =
          protocellSteadyDensity s η lam θ (fastSlowModalFormula s η lam θ) ↔
        x = fastSlowModalFormula s η lam θ) ∧
      (η = 0 → (fastSlowModalFormula s η lam θ = 1 ↔ θ = 1))) ∧
    (η < 1 →
      (∀ᶠ lam : ℝ in atTop, s * (θ + 1) < lam * (1 - η)) ∧
      Tendsto (fun lam : ℝ => fastSlowModalFormula s η lam θ) atTop
        (nhds (if η < (1 : ℝ) / 2 then 1 else 1 / η - 1))) ∧
    (η = 1 →
      (¬ ∃ lam : ℝ, s * (θ + 1) < lam * (1 - η)) ∧
      Tendsto (fun lam : ℝ => fastSlowModalFormula s η lam θ) atTop (nhds 0)) ∧
    ((1 : ℝ) / 2 < η →
      1 / (2 * η) ∈ Icc (0 : ℝ) 1 ∧
      IsMaxOn (fastSlowFitness η) (Icc (0 : ℝ) 1) (1 / (2 * η)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        fastSlowFitness η x = fastSlowFitness η (1 / (2 * η)) ↔ x = 1 / (2 * η)) ∧
      1 / η - 1 < 1 / (2 * η))

end WantedExt.Biology.ModalProtocellCompositionWanted
