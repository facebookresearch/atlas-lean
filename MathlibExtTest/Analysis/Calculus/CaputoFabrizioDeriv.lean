/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.CaputoFabrizioDeriv

/-!
# Caputo–Fabrizio derivative checks

Focused checks for `MathlibExt.Analysis.Calculus.CaputoFabrizioDeriv`: the derivative vanishes at
its lower terminal and on constants, and at order `0`, where the kernel is `1`, the derivative of
the identity is `M (t - a)`.

These are elaboration and non-vacuity checks, not new results.
-/

namespace MathlibExtTest.Analysis.Calculus.CaputoFabrizioDeriv

open MetaMathlibExt

/-- The derivative vanishes at the lower terminal. -/
example (M α a : ℝ) (u : ℝ → ℝ) : caputoFabrizioDeriv M α a u a = 0 :=
  caputoFabrizioDeriv_self M α a u

/-- A constant function has derivative `0` at every time. -/
example (M α a t : ℝ) : caputoFabrizioDeriv M α a (fun _ => (2 : ℝ)) t = 0 := by
  simp

/-- At order `0` the kernel is `1`, so the derivative of the identity is `M (t - a)`. -/
example (M a t : ℝ) : caputoFabrizioDeriv M 0 a (fun τ => τ) t = M * (t - a) := by
  simp [caputoFabrizioDeriv]

end MathlibExtTest.Analysis.Calculus.CaputoFabrizioDeriv
