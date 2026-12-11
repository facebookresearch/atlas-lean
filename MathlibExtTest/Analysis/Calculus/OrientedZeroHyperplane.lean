/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.OrientedZeroHyperplane
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Pow

open OrientedZeroHyperplane Set Filter
open scoped Topology Gradient

-- A cubic perturbation has the same transverse derivative at zero as the identity.
example : (∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t + t ^ 3) ∧ ∀ᶠ t in 𝓝[<] (0 : ℝ), t + t ^ 3 < 0 := by
  apply sign_near_transverse_zero (g := fun t : ℝ => t + t ^ 3) (d := 1) _ (by norm_num) zero_lt_one
  simpa using (hasDerivAt_id (0 : ℝ)).fun_add (hasDerivAt_pow 3 (0 : ℝ))

-- The half-space argument only needs differentiability along one line; this function has kinks
-- away from that line's origin, where x=0 and y≠0.
private noncomputable def kink (p : ℝ × ℝ) : ℝ := p.2 * (1 + |p.1|)

example : 0 < kink (3, 2) ∧ kink (-3, -2) < 0 := by
  let L := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h0 (z : ℝ × ℝ) : kink z = 0 ↔ L z = 0 := by
    have hn : (1 : ℝ) + |z.1| ≠ 0 := by positivity
    simp [kink, L, hn]
  obtain ⟨hp, hn⟩ := signs_on_half_spaces (f := kink) (by unfold kink; fun_prop) L h0
    (v := ((0, 1) : ℝ × ℝ)) (d := 1) (by norm_num [L]) (by
      simpa [kink] using hasDerivAt_id' (0 : ℝ)) zero_lt_one
  exact ⟨hp _ (by norm_num [L]), hn _ (by norm_num [L])⟩

-- The Euclidean gradient hypothesis is realized by the second coordinate projection.
example : let P := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
    (∀ p, 0 < p 1 → 0 < P p) ∧ ∀ p, p 1 < 0 → P p < 0 := by
  let v := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v
  have hL : HasGradientAt L v 0 := hasGradientAt_iff_hasFDerivAt.mpr L.hasFDerivAt
  have heq : (L : EuclideanSpace ℝ (Fin 2) → ℝ) = EuclideanSpace.proj 1 := by
    funext p; simp [L, v, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  obtain ⟨hp, hn⟩ := signs_of_vertical_gradient L.differentiable (by rw [heq]; intro p; rfl)
    hL.gradient
  rw [heq] at hp hn
  exact ⟨hp, hn⟩
