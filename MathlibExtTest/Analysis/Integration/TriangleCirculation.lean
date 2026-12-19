/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.TriangleCirculation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set MeasureTheory TriangleCirculation

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev sides {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c : E) :=
  ((Path.segment a b).trans (Path.segment b c)).trans (Path.segment c a)

-- Lebl II, Exercise 10.6.5: the unsigned shoelace formula for the actual Lebesgue area.
example (a b c : Plane) : volume.real (convexHull ℝ ({a, b, c} : Set Plane)) =
    |a 0 * b 1 + b 0 * c 1 + c 0 * a 1 - a 1 * b 0 - b 1 * c 0 - c 1 * a 0| / 2 := by
  obtain ⟨hs, hv⟩ := area_via_boundary a b c
  rw [← hv, ← hs, abs_mul]; norm_num

-- Reversing a translated triangle changes its circulation from +3 to −3 but leaves its area 3.
example : let a : Plane := !₂[1, 1]
    let b : Plane := !₂[3, 1]
    let c : Plane := !₂[1, 4]
    let η := fun p : Plane => p 0 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    curveIntegral η (sides a b c) = 3 ∧ curveIntegral η (sides a c b) = -3 ∧
      volume.real (convexHull ℝ ({a, b, c} : Set Plane)) = 3 := by
  intro a b c η
  have h := (area_via_boundary a b c).1
  have h' := (area_via_boundary a c b).1
  change 2 * curveIntegral η (sides a b c) = _ at h
  change 2 * curveIntegral η (sides a c b) = _ at h'
  norm_num [a, b, c] at h h'
  have hp : curveIntegral η (sides a b c) = 3 := by linarith only [h]
  refine ⟨hp, by linarith only [h'], ?_⟩
  have v := (area_via_boundary a b c).2
  change |curveIntegral η (sides a b c)| = _ at v
  rw [← v, hp]; norm_num

-- A repeated vertex yields zero circulation even for a nonsymmetric bilinear coefficient.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (k : E →L[ℝ] ℝ) (a b : E) : curveIntegral (fun x => B x + k) (sides a b a) = 0 := by
  simpa [sides] using affine_circulation B k a b a

-- Vanishing on all origin-based triangles forces symmetry even in the presence of a constant term.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (k : E →L[ℝ] ℝ) (h : ∀ u v : E, curveIntegral (fun x => B x + k) (sides 0 u v) = 0)
    (u v : E) : B u v = B v u := (vanishing_iff_symmetric B k).mp h u v

-- Conversely, scalar multiplication is symmetric and gives zero circulation even if a side repeats.
example (k : ℝ →L[ℝ] ℝ) (u v : ℝ) :
    curveIntegral (fun x => ContinuousLinearMap.mul ℝ ℝ x + k) (sides 0 u v) = 0 :=
  (vanishing_iff_symmetric _ k).mpr (fun x y => mul_comm x y) u v

-- Nonconstant curl: for x² dy on (0,0) → (1,0) → (1,1) → (0,0), the integral is 2/3.
example : let η := fun p : ℝ × ℝ => p.1 ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ
    curveIntegral η (sides 0 (1, 0) (1, 1)) = 2 / 3 := by
  intro η
  have hD (p : ℝ × ℝ) := (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).smul_const
    (ContinuousLinearMap.snd ℝ ℝ ℝ)).fderiv
  rw [green_triangle (η := η) (by dsimp [η]; fun_prop)]
  change (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, _) = _
  have he (s t : ℝ) : let u : ℝ × ℝ := (1, 0) - 0
      let v : ℝ × ℝ := (1, 1) - (1, 0)
      let p := (0 : ℝ × ℝ) + s • (u + t • v)
      s * (fderiv ℝ η p u v - fderiv ℝ η p v u) = 2 * s ^ 2 := by
    dsimp only; unfold η; rw [hD]
    simp [smul_apply, ContinuousLinearMap.smulRight_apply]; ring
  simp_rw [he, intervalIntegral.integral_const]; simp only [sub_zero, one_smul]
  rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num
