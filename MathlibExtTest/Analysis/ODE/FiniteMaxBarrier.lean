/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.Analysis.ODE.FiniteMaxBarrier

open Filter Set Real MathlibExt.Analysis.ODE
open scoped Topology

-- Both `s` and `-s` attain the maximum `0` at `0`, with derivatives `1` and `-1`; the right slopes
-- of `|s| = max(s, -s)` at `0` are eventually below `2`.
example : ∀ᶠ z in 𝓝[>] (0 : ℝ),
    slope (fun s => Finset.univ.sup' Finset.univ_nonempty
      (fun j : Fin 2 => ![fun s : ℝ => s, fun s => -s] j s)) 0 z < 2 := by
  refine eventually_slope_sup'_lt (d := ![1, -1]) (fun i => ?_) fun i _ => ?_
  · fin_cases i
    · exact hasDerivAt_id' (0 : ℝ)
    · exact hasDerivAt_neg' (0 : ℝ)
  · fin_cases i <;> norm_num

-- Two copies of `e^{-x}` decay to `L = 0` at the rate `κ = 1`; the barrier with `ε = C = 1` from
-- `a = 0` gives `e^{-x} ≤ 1 + e^{-x}`.
example {x : ℝ} (hx : 0 ≤ x) :
    Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 2 => exp (-x)) ≤
      0 + 1 + 1 * exp (-1 * (x - 0)) := by
  refine sup'_le_barrier (g := fun _ s => exp (-s)) (g' := fun _ s => -exp (-s)) one_pos one_pos
    zero_le_one (fun _ s _ => by simpa using (hasDerivAt_neg s).exp) ?_ ?_ hx
  · simp
  · intro s _ i _ _ _
    simp
