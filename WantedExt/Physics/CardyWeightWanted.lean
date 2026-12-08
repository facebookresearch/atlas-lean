/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.Analysis.SpecialFunctions.ModifiedBesselFirstKind

/-! # The Cardy weight and the vacuum action -/

open MeasureTheory
open scoped ENNReal

namespace WantedExt.Physics

@[expose] public section

/-- The order-zero modified Bessel kernel $K_\alpha(t) = I_0(4\pi\sqrt{\alpha t})$, for real
$\alpha$ and $t$, with Lean's real square root (which is $0$ at negative arguments). -/
noncomputable def cardyKernel (α t : ℝ) : ℝ :=
  MetaMathlibExt.modifiedBesselI_zero (4 * Real.pi * Real.sqrt (α * t))

/-- The Cardy weight $V_c(t) = K_a(t) - 2K_{a-1}(t) + K_{a-2}(t)$ at central charge $c$, with
$a = (c - 1)/12$. -/
noncomputable def cardyWeight (c t : ℝ) : ℝ :=
  let a := (c - 1) / 12
  cardyKernel a t - 2 * cardyKernel (a - 1) t + cardyKernel (a - 2) t

/-- The Cardy density $\rho_c(t) = 2\pi V_c(t)$. -/
noncomputable def cardyDensity (c t : ℝ) : ℝ :=
  2 * Real.pi * cardyWeight c t

/-- The weighted mass of a real or complex function $g$: the extended nonnegative Lebesgue integral
over $t > 0$ of $\mathrm{ofReal}(\|g(t)\|\, V_c(t))$, which may be infinite; $\|g(t)\|$ is $|g(t)|$
for real $g$. -/
noncomputable def cardyMass {𝕜 : Type*} [RCLike 𝕜] (c : ℝ) (g : ℝ → 𝕜) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (‖g t‖ * cardyWeight c t)

/-- For real or complex $g$, if $t \mapsto \rho_c(t)\, g(t)$ is integrable on $(0, \infty)$, the
value is the negative of its integral there. -/
noncomputable def cardyVacuumAction {𝕜 : Type*} [RCLike 𝕜] (c : ℝ) (g : ℝ → 𝕜)
    (_hg : IntegrableOn (fun t => cardyDensity c t • g t) (Set.Ioi 0)) : 𝕜 :=
  -(∫ t in Set.Ioi (0 : ℝ), cardyDensity c t • g t)

/-- **The Cardy weight and its transforms.** For `c ≥ 40`, put `a = (c - 1) / 12`. The Bessel kernel
has Laplace transform `β⁻¹ exp (2π α / β)` with normalization `2π`, and the Cardy density has
transform `β⁻¹ exp (2π a / β) (1 - exp (-2π / β))²`, without another normalization factor. For
`β > 0`, the functions `t ↦ K_α(t) exp (−2πβt)` (for `α ≥ 0`) and `t ↦ ρ_c(t) exp (−2πβt)` are
absolutely integrable on `(0, ∞)`. Their integrals there, multiplied by `2π` for the kernel only,
have the values above. The weight is at least `8π⁴t²` on the nonnegative half-line, vanishes at
zero, and is strictly positive for `t > 0`.

For real or complex test functions, the weighted mass is the nonnegative extended integral of
`‖g(t)‖ V(t)`; when this integrand is integrable, it equals the corresponding real integral.
Half-line integrals use `(0, ∞)`.

Equations (2.11)–(2.13) give the transform formulas and the weight bound. The cited passage does not
prove the extended-integral comparison for real or complex test functions; that is an additional
target here.

Source: Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1
(November 2026), §2.4, equations (2.11)–(2.13), p. 11, an unrefereed preprint,
https://hexagonmath.org/pdf/2611.00174v1#page=11. -/
public theorem_wanted cardyWeight_laplaceTransforms {𝕜 : Type*} [RCLike 𝕜]
    (c : ℝ) (hc : 40 ≤ c) :
    let a := (c - 1) / 12
    (∀ (α β : ℝ), 0 ≤ α → 0 < β →
      IntegrableOn (fun t => cardyKernel α t * Real.exp (-2 * Real.pi * β * t))
        (Set.Ioi 0) ∧
      2 * Real.pi * (∫ t in Set.Ioi (0 : ℝ),
        cardyKernel α t * Real.exp (-2 * Real.pi * β * t)) =
          β⁻¹ * Real.exp (2 * Real.pi * α / β)) ∧
    (∀ (β : ℝ), 0 < β →
      IntegrableOn (fun t => cardyDensity c t * Real.exp (-2 * Real.pi * β * t))
        (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), cardyDensity c t * Real.exp (-2 * Real.pi * β * t)) =
        β⁻¹ * Real.exp (2 * Real.pi * a / β) * (1 - Real.exp (-2 * Real.pi / β)) ^ 2) ∧
    (∀ (t : ℝ), 0 ≤ t → 8 * Real.pi ^ 4 * t ^ 2 ≤ cardyWeight c t) ∧
    cardyWeight c 0 = 0 ∧
    (∀ (t : ℝ), 0 < t → 0 < cardyWeight c t) ∧
    (∀ (g : ℝ → 𝕜), IntegrableOn (fun t => ‖g t‖ * cardyWeight c t) (Set.Ioi 0) →
      cardyMass c g = ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), ‖g t‖ * cardyWeight c t))

end

end WantedExt.Physics
