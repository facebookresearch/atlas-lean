/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.AngularGradientTail
import MathlibExt.Analysis.Calculus.XYOverNormSqDiscontinuity

open Set Real MeasureTheory AngularGradientTail
open MathlibExt.Analysis.Calculus.XYOverNormSqDiscontinuityWanted

private noncomputable abbrev q (x y : ℝ) := x * y / (x ^ 2 + y ^ 2)
private noncomputable abbrev dx (p : ℝ × ℝ) := deriv (fun x => q x p.2) p.1
private noncomputable abbrev dy (p : ℝ × ℝ) := deriv (fun v => q p.1 v) p.2
private noncomputable abbrev G (p : ℝ × ℝ) := √(dx p ^ 2 + dy p ^ 2)

-- Jiří Lebl, Basic Analysis II, v6.3, §8.4, Exercise 8.4.2, p. 50,
-- https://www.jirka.org/ra/: both partials exist, but each fails to be continuous. At the origin
-- the two zero partials do not give a Fréchet derivative: use the existing discontinuity theorem.
example : HasDerivAt (fun x => q x 0) 0 0 ∧ HasDerivAt (fun y => q 0 y) 0 0 ∧
    ¬ DifferentiableAt ℝ (fun p : ℝ × ℝ => q p.1 p.2) 0 := by
  refine ⟨by simpa [q] using (partials 0 0).1, by simpa [q] using (partials 0 0).2, ?_⟩
  have H := continuousOn_compl_and_not_continuousAt_mul_div_sq_add_sq
    (fun p => q p.1 p.2) ⟨fun _ _ => rfl, by simp [q]⟩
  exact fun hd => H.2 hd.continuousAt

example : ¬ ContinuousAt dx (0, 0) ∧ ¬ ContinuousAt dy (0, 0) :=
  AngularGradientTail.not_continuousAt

-- On the vertical axis the horizontal partial is unbounded, not just discontinuous. The two
-- diagonal rays through (1,1) and (1,−1) have both partials zero away from the origin.
example (t : ℝ) (ht : t ≠ 0) : dx (0, t) = 1 / t ∧ dy (t, 0) = 1 / t ∧
    G (t, t) = 0 ∧ G (t, -t) = 0 := by
  simp only [dx, dy, G, q, (partials _ _).1.deriv, (partials _ _).2.deriv]
  constructor
  · field_simp [ht]; ring
  constructor
  · field_simp [ht]; ring
  · simp

-- The exact distribution gives the same normalized squared tail at every positive threshold.
example {a : ℝ} (ha : 0 < a) : a ^ 2 * volume.real {p : ℝ × ℝ | a < G p} = π / 2 := by
  rw [Measure.real_def, superlevel_area ha, ENNReal.toReal_ofReal (by positivity)]
  field_simp [ha.ne']

-- At threshold two this is a positive-area set, even though the gradient vanishes along
-- both diagonals. It has one quarter of the area above threshold one.
example : volume.real {p : ℝ × ℝ | 2 < G p} = π / 8 ∧
    4 * volume.real {p : ℝ × ℝ | 2 < G p} = volume.real {p : ℝ × ℝ | 1 < G p} := by
  simp only [Measure.real_def, superlevel_area (by norm_num : (0 : ℝ) < 2),
    superlevel_area zero_lt_one, ENNReal.toReal_ofReal (by positivity : 0 ≤ π / (2 * 2 ^ 2)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ π / (2 * 1 ^ 2))]
  constructor <;> ring
