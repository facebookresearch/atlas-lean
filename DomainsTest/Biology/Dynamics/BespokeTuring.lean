/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.BespokeTuring

/-!
# Tests for polynomial kinetics with a prescribed Turing parameter region

The steady state of the kinetics for `α = 3`, the system for `α = 2`, and the circular region
`S(a, b) = 1 - a² - b²` of the source's Section 3.1 with this module's kinetics and `D = 8`: the
supremum of `(√S + √(S + 2))²` over the disk is at most `(1 + √3)² < 8`, so every parameter of the
disk is Turing unstable, with one domain length for all of them.

Source: T. E. Woolley, A. L. Krause and E. A. Gaffney, *Bespoke Turing systems*, Bull. Math. Biol.
83 (2021), 41, Section 2.2 and Section 3.1.
-/

namespace DomainsTest.Biology.Dynamics.BespokeTuring

open Matrix MathlibExt.Biology.Dynamics.TuringPatterns MathlibExt.Biology.Dynamics.BespokeTuring

-- For `α = 3` the kinetics `f = 1 - 2 u + u³ v` and `g = G + (F - G) v - F u v` vanish at `(1, 1)`.
example (F G : ℝ) : bespokeF 3 1 1 = 0 ∧ bespokeG F G 1 1 = 0 :=
  let h := bespokeKinetics_turingUnstable (n := 0) 3 F G (by norm_num) (fun _ => 0) 0
  ⟨h.1, h.2.1⟩

-- For `α = 2`, `f = -u + u² v`, and `f_u = 1` at `(1, 1)`.
example (u v : ℝ) : bespokeF 2 u v = -u + u ^ 2 * v ∧
    HasDerivAt (fun u => bespokeF 2 u 1) 1 1 :=
  let h := bespokeKinetics_turingUnstable (n := 0) 2 0 0 le_rfl (fun _ => 0) 0
  ⟨(h.2.2.2.2.2.2.1 0 u v).1, h.2.2.1⟩

-- The disk `S(p) = 1 - ‖p‖² > 0` with `D = 8`: Turing instability at every parameter, and one
-- domain length for all parameters.
example :
    (∀ p : EuclideanSpace ℝ (Fin 2), 0 < 1 - ‖p‖ ^ 2 →
      (!![1, 1; -((1 - ‖p‖ ^ 2) + 2), -2] : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz ∧
        ∃ k : ℝ, IsUnstableMode !![1, 1; -((1 - ‖p‖ ^ 2) + 2), -2] 1 8 k) ∧
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ p : EuclideanSpace ℝ (Fin 2), 0 < 1 - ‖p‖ ^ 2 →
      ∃ m : ℕ, 1 ≤ m ∧
        IsUnstableMode !![1, 1; -((1 - ‖p‖ ^ 2) + 2), -2] 1 8 (neumannWavenumber L m) := by
  have bound : ∀ p : EuclideanSpace ℝ (Fin 2),
      (Real.sqrt (1 - ‖p‖ ^ 2) + Real.sqrt (1 - ‖p‖ ^ 2 + 2)) ^ 2 ≤ (1 + Real.sqrt 3) ^ 2 := by
    intro p
    have h0 : 0 ≤ ‖p‖ ^ 2 := sq_nonneg _
    have ha : Real.sqrt (1 - ‖p‖ ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one
    have hb : Real.sqrt (1 - ‖p‖ ^ 2 + 2) ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by linarith)
    exact pow_le_pow_left₀ (by positivity) (add_le_add ha hb) 2
  have h8 : (1 + Real.sqrt 3) ^ 2 < 8 := by
    have h3 : Real.sqrt 3 < 2 := by
      have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < 2 ^ 2)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at this
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have hsup : (⨆ p ∈ {p : EuclideanSpace ℝ (Fin 2) | 0 < 1 - ‖p‖ ^ 2},
      (((Real.sqrt (1 - ‖p‖ ^ 2) + Real.sqrt (1 - ‖p‖ ^ 2 + 2)) ^ 2 : ℝ) : EReal)) <
        ((8 : ℝ) : EReal) :=
    lt_of_le_of_lt (iSup₂_le fun p _ => EReal.coe_le_coe_iff.mpr (bound p))
      (EReal.coe_lt_coe_iff.mpr h8)
  exact (bespokeKinetics_turingUnstable 2 0 0 le_rfl (fun p => 1 - ‖p‖ ^ 2) 8).2.2.2.2.2.2.2 hsup

end DomainsTest.Biology.Dynamics.BespokeTuring
