/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.SplicingKinetics

/-!
# Tests for splicing kinetics and RNA velocity

With transcription rate `α = 2`, splicing rate `β = 1` and degradation rate `γ = 2`, the steady
state is `(u*, s*) = (2, 1)` and `γ̃ = 2`. Starting at the steady state, the explicit solution
stays there; both branches of `spliced` start at `s₀`; the steady states of `(β, γ) = (1, 2)` and
`(3, 6)` coincide, while those of `(1, 2)` and `(1, 3)` differ.
-/

namespace DomainsTest.Biology.Dynamics.SplicingKinetics

open Domains.Biology.Dynamics.SplicingKinetics

-- The steady state of `u̇ = 2 - u`, `ṡ = u - 2s` is `(2, 1)`.
example : (2 - 1 * (2 : ℝ) = 0 ∧ rnaVelocity 1 2 2 1 = 0) :=
  ((splicing_steady_state one_ne_zero two_pos).1 2 2 1).mpr ⟨by norm_num, by norm_num⟩

-- Starting at the steady state, the explicit solution stays there.
example (t : ℝ) : unspliced 2 1 2 t = 2 ∧ spliced 2 1 2 2 1 t = 1 := by
  constructor
  · simp only [unspliced]
    ring
  · simp only [spliced, show (1 : ℝ) ≠ 2 by norm_num, ite_false]
    ring

-- The resonant branch is the one taken when `β = γ`, and it starts at `s₀`.
example (α u₀ s₀ : ℝ) : spliced α 3 3 u₀ s₀ 0 = s₀ :=
  ((splicing_solution (α := α) u₀ s₀ three_ne_zero three_ne_zero).1.2.1)

-- The non-resonant branch starts at `s₀` too.
example (α u₀ s₀ : ℝ) : spliced α 1 2 u₀ s₀ 0 = s₀ :=
  ((splicing_solution (α := α) u₀ s₀ one_ne_zero two_ne_zero).1.2.1)

-- Same ratio `γ / β = 2`: the same steady states.
example : steadyStates 1 2 = steadyStates 3 6 :=
  ((splicing_steady_state one_ne_zero two_pos).2.2.2.1 3 6 three_ne_zero (by norm_num)).mpr
    (by norm_num)

-- Different ratios: different steady states.
example : steadyStates 1 2 ≠ steadyStates 1 3 := fun h =>
  absurd (((splicing_steady_state one_ne_zero two_pos).2.2.2.1 1 3 one_ne_zero three_pos).mp h)
    (by norm_num)

-- A solution of the model on `[0, ∞)` equals the explicit one there.
example (u s : ℝ → ℝ) (h : IsSplicingSolution 2 1 2 2 1 u s) (t : ℝ) (ht : 0 ≤ t) :
    u t = 2 ∧ s t = 1 := by
  obtain ⟨hu, hs⟩ := (splicing_solution (α := 2) 2 1 one_ne_zero two_ne_zero).2 u s h t ht
  rw [hu, hs]
  constructor
  · simp only [unspliced]
    ring
  · simp only [spliced, show (1 : ℝ) ≠ 2 by norm_num, ite_false]
    ring

-- Pulse with `ρ = 1`: the transcription rate is recovered from labelled unspliced RNA.
example (t : ℝ) (ht : t ≠ 0) :
    (2 : ℝ) = 1 * unspliced 2 1 0 t / (1 - Real.exp (-1 * t)) :=
  ((splicing_labelling one_ne_zero (by norm_num : (1 : ℝ) ≠ 2) t).2.2 ht 2 0).1

end DomainsTest.Biology.Dynamics.SplicingKinetics
