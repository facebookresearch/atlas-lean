/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Interpolation.ChebyshevBarycentricWeights
import Mathlib.Tactic.NormNum

open Finset Lagrange Polynomial Real

-- With two roots the first weight is positive, and the second is its negative.
example :
    let x (j : ℕ) := cos ((2 * (j : ℝ) + 1) * π / 4)
    let w := nodalWeight (range 2) x
    0 < w 0 ∧ w 1 = -w 0 := by
  obtain ⟨c, d, hc, _, hw, _⟩ := (chebyshev_barycentric_weights 1 (by decide)).1
  have h0 := hw 0 (by decide)
  have h1 := hw 1 (by decide)
  dsimp at h0 h1 ⊢
  norm_num at h0 h1 ⊢
  rw [show (3 : ℝ) * π / 4 = π - π / 4 by ring, sin_pi_sub, sin_pi_div_four] at h1
  rw [h0, h1]
  exact ⟨mul_pos hc (by positivity), rfl⟩

-- Three extrema have both half weights at the endpoints and a negative full interior weight.
example :
    let w := nodalWeight (range 3) (Chebyshev.node 2)
    ∃ c : ℝ, 0 < c ∧ w 0 = c / 2 ∧ w 1 = -c ∧ w 2 = c / 2 := by
  obtain ⟨_, c, _, hc, _, hw⟩ := (chebyshev_barycentric_weights 2 (by decide)).1
  have h0 := hw 0 (by decide)
  have h1 := hw 1 (by decide)
  have h2 := hw 2 (by decide)
  dsimp at h0 h1 h2 ⊢
  norm_num at h0 h1 h2
  exact ⟨c, hc, by linarith, h1, by linarith⟩

-- The interior-to-endpoint bound at the extrema is attained.
example : |nodalWeight (range 3) (Chebyshev.node 2) 1| =
    2 * |nodalWeight (range 3) (Chebyshev.node 2) 0| := by
  obtain ⟨_, c, _, hc, _, hw⟩ := (chebyshev_barycentric_weights 2 (by decide)).1
  have h0 := hw 0 (by decide)
  have h1 := hw 1 (by decide)
  dsimp at h0 h1
  norm_num at h0 h1
  rw [h1, h0, abs_neg, abs_mul, abs_of_pos hc]
  norm_num
  ring

-- The first-kind bound applies to the middle root and an outer root of T₃.
example :
    let x (j : ℕ) := cos ((2 * (j : ℝ) + 1) * π / 6)
    |nodalWeight (range 3) x 1| ≤ 3 * |nodalWeight (range 3) x 0| := by
  simpa only [Nat.cast_ofNat, show (2 : ℝ) * 2 + 2 = 6 by norm_num,
    show (2 : ℝ) + 1 = 3 by norm_num] using
    ((chebyshev_barycentric_weights 2 (by decide)).2.1 1 (by decide) 0 (by decide)).1

-- Moving to [2, 6] divides the raw weights of both three-point families by four.
example :
    let x (j : ℕ) := cos ((2 * (j : ℝ) + 1) * π / 6)
    let move (t : ℝ) := 4 + 2 * t
    nodalWeight (range 3) (move ∘ x) 1 = nodalWeight (range 3) x 1 / 4 ∧
    nodalWeight (range 3) (move ∘ Chebyshev.node 2) 1 =
      nodalWeight (range 3) (Chebyshev.node 2) 1 / 4 := by
  have h := (chebyshev_barycentric_weights 2 (by decide)).2.2 2 6 (by norm_num) 1 (by decide)
  have hm : (fun x : ℝ => 2 + (6 - 2) * (x + 1) / 2) = fun x => 4 + 2 * x := by
    funext x
    ring
  dsimp at h ⊢
  rw [hm] at h
  norm_num at h
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
