/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.QuadraticDelay
import Mathlib.Tactic.NormNum

open Complex Filter
open scoped Topology
-- At frequency one the cosine numerator is zero. The signed phase is -π/2, not zero.
private theorem signedPhase : (⟨0, 2, 1, 0⟩ : QuadraticDelay).phase 1 = -(Real.pi / 2) := by
  change Complex.arg _ = _
  convert Complex.arg_neg_I using 2
  norm_num [Complex.ext_iff]

-- The principal-phase term is negative, so the first physical delay has index one.
example : (⟨0, 2, 1, 0⟩ : QuadraticDelay).characteristic (3 * Real.pi / 2) I = 0 := by
  let q : QuadraticDelay := ⟨0, 2, 1, 0⟩
  have hp : q.phase 1 = -(Real.pi / 2) := signedPhase
  have := (q.imaginaryRoot_iff (ω := 1) (τ := 3 * Real.pi / 2) zero_lt_one (by positivity)
    (by norm_num [q])).mpr ⟨by norm_num [q, QuadraticDelay.frequencyPoly], 1,
      by rw [hp]; norm_num; ring⟩
  simpa [q] using this

-- At a double squared frequency there is one distinct frequency, not two crossings.
example : {u : ℝ | 0 < u ∧ ∃ τ ≥ 0,
    (⟨1, 1, 1, 0⟩ : QuadraticDelay).characteristic τ (√u * I) = 0}.ncard = 1 := by
  rw [QuadraticDelay.ncard_crossingSquares ⟨1, 1, 1, 0⟩ (by norm_num)]
  norm_num

-- A zero count means that there is no crossing, not that the set is infinite.
example : {u : ℝ | 0 < u ∧ ∃ τ ≥ 0,
    (⟨3, 1, 1, 0⟩ : QuadraticDelay).characteristic τ (√u * I) = 0} = ∅ := by
  let q : QuadraticDelay := ⟨3, 1, 1, 0⟩
  have hc : q.c ≠ 0 := by norm_num [q]
  apply (Set.ncard_eq_zero (q.finite_crossingSquares hc)).mp
  rw [q.ncard_crossingSquares hc]
  norm_num [q]

-- The upper frequency of z² + 5/2 + (3/2) exp(-zτ) is 2. Its branch crosses right at zero.
example : ∃ g : ℝ → ℂ, g 0 = 2 * I ∧
    (∀ᶠ t in 𝓝 0, (⟨0, 5 / 2, 0, 3 / 2⟩ : QuadraticDelay).characteristic t (g t) = 0) ∧
    0 < deriv (fun t => (g t).re) 0 := by
  let q : QuadraticDelay := ⟨0, 5 / 2, 0, 3 / 2⟩
  have hr : q.characteristic 0 ((2 : ℝ) * I) = 0 := by
    norm_num [q, QuadraticDelay.characteristic, mul_pow, Complex.I_sq]
  obtain ⟨g, v, hg, hbranch, -, hd, hs⟩ := q.exists_crossingBranch (by norm_num) hr
    (by norm_num [q]) (by norm_num [q])
  refine ⟨g, by simpa using hg, hbranch, ?_⟩
  rw [hd.deriv]
  norm_num [q] at hs
  linarith
