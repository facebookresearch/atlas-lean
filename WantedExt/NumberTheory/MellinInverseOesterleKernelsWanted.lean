/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.MellinInverseProductOfTransforms

/-! # Inverse Mellin transforms of Oesterlé's kernels times transforms of positive measures -/

namespace MetaMathlibExt

@[expose] public section

open Complex MeasureTheory Set

/-- **Inverse Mellin transforms of Oesterlé's kernels times transforms of positive measures.**
Let `σ > 1` and let `G(s)` be one of `s² / (s - 1/2)⁵`,
`(s / (s - 1)) / (s - 1/2)³`, or `(s / (s - 1))² / (s - 1/2)³`.
For positive measures `μ_j` on `(0, ∞)` with integrable `t ↦ t^{-σ}`, put
`μ̂_j(s) = ∫ t^{-s} dμ_j(t)` and `H(x) = mellinInv σ G x`.
Then `y ↦ G(σ + iy)` is integrable. For every `x > 0`, the inverse Mellin integral
of `(∏ j, μ̂_j) * G` converges absolutely, `t ↦ H(x * ∏ j, t j)` is integrable
for the product measure, and the inverse Mellin integral equals the integral of this function.

The measures are modeled on `ℝ` and restricted to `Ioi 0`, as in
`mellinInv_prod_transform_inv_sub_pow`. No additional σ-finiteness hypothesis is needed.
Mathlib's `mellinInv` includes the factor `1 / (2 * π)`.

Source: Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*,
Séminaire Bourbaki, exposé 631, Astérisque 121–122 (1985), §3.3, Lemme 2 (p. 315),
for the pure-power kernel; §3.4, proof of Proposition 1 (p. 317), for the Fubini
applications of (3.4.7)–(3.4.9). The formulation for arbitrary admissible measures and
all three kernels is the statement of this task, not the statement of Lemme 2. -/
public theorem_wanted mellinInv_prod_transform_oesterle_kernels {σ : ℝ} (hσ : 1 < σ)
    (G : ℂ → ℂ)
    (hG : G = (fun s : ℂ => s ^ 2 / (s - 1 / 2) ^ 5) ∨
      G = (fun s : ℂ => (s / (s - 1)) / (s - 1 / 2) ^ 3) ∨
      G = (fun s : ℂ => (s / (s - 1)) ^ 2 / (s - 1 / 2) ^ 3))
    {r : ℕ} (μ : Fin r → Measure ℝ)
    (hμ : ∀ j, IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) (μ j)) :
    Integrable (fun y : ℝ => G ((σ : ℂ) + y * I)) ∧
      (∀ x : ℝ, 0 < x →
        Integrable (fun y : ℝ => (x : ℂ) ^ (-((σ : ℂ) + y * I)) •
          ((∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-((σ : ℂ) + y * I)) ∂μ j) *
            G ((σ : ℂ) + y * I))) ∧
        Integrable (fun t : Fin r → ℝ => mellinInv σ G (x * ∏ j, t j))
          (Measure.pi (fun j => (μ j).restrict (Ioi 0))) ∧
        mellinInv σ (fun s => (∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂μ j) * G s) x =
          ∫ t, mellinInv σ G (x * ∏ j, t j)
            ∂Measure.pi (fun j => (μ j).restrict (Ioi 0)))

end

end MetaMathlibExt
