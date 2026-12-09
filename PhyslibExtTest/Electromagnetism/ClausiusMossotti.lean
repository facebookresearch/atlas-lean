/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Electromagnetism.ClausiusMossotti
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Tests for the Clausius–Mossotti relation

A noncritical dielectric with positive density and permittivity and a nonzero field determines
its dielectric constant; a critical-density instance has no nonzero-field solution.
The dilute-limit remainder bound implies that the dielectric response tends to zero.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Section 11-4, Eqs. (11.24)–(11.25), and Section 11-5,
Eqs. (11.26)–(11.29).
-/

open Asymptotics Filter Topology

namespace MathlibExtTest.Physics.ClausiusMossotti

example (κ : ℝ) (hκ : (3 / 2 : ℝ) = (κ - 1) * 1 * 1) :
    κ = 5 / 2 ∧ (κ - 1) / (κ + 2) = 1 / 3 := by
  have h := MathlibExt.Physics.clausius_mossotti.1
    (N := 1) (α := 1) (ε₀ := 1) (P := 3 / 2) (E := 1) (κ := κ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hκ (by norm_num)
  constructor
  · norm_num at h
    linarith [h.1]
  · simpa using h.2

example : ¬ ∃ P E : ℝ, E ≠ 0 ∧ P = 3 * (E + P / 3) := by
  simpa using MathlibExt.Physics.clausius_mossotti.2.1
    (N := 3) (α := 1) (ε₀ := 1) (by norm_num) (by norm_num) (by norm_num)

example : Tendsto (fun x : ℝ => x / (1 - x / 3)) (𝓝 0) (𝓝 0) := by
  have hid : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) := tendsto_id
  have hsq : Tendsto (fun x : ℝ => x ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using hid.pow 2
  have h := MathlibExt.Physics.clausius_mossotti.2.2.trans_tendsto hsq
  simpa using h.add hid

end MathlibExtTest.Physics.ClausiusMossotti
