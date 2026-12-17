/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.LienardSystem
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Tests for the planar Liénard system

* The two components of the field are $y - f(x)$ and $-x$.
* The origin is an equilibrium, by $f(0) = 0$.
* With $f = 0$ the field is the rotation $(x, y) \mapsto (y, -x)$ of the harmonic oscillator.
* With $f(x) = x^3 - x$, of van der Pol type, the field at $(1, 0)$ is $(0, -1)$.
-/

open MathlibExt.Dynamics.LienardSystem MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics

namespace MathlibExtTest.Dynamics.LienardSystem

/-- The two components of the field. -/
theorem lienardField_apply (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f Set.univ) (h0 : f 0 = 0)
    (p : Plane) :
    lienardField f hf h0 p 0 = p 1 - f (p 0) ∧ lienardField f hf h0 p 1 = -p 0 := by
  simp [lienardField]

/-- The origin is an equilibrium of the planar Liénard system. -/
theorem lienardField_zero (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f Set.univ) (h0 : f 0 = 0) :
    lienardField f hf h0 0 = 0 := by
  ext i
  fin_cases i <;> simp [lienardField, h0]

/-- With no damping, the field is the rotation of the harmonic oscillator. -/
theorem lienardField_const_zero (p : Plane) :
    lienardField (fun _ => 0) contDiffOn_const rfl p = !₂[p 1, -p 0] := by
  simp [lienardField]

/-- With $f(x) = x^3 - x$, the field at $(1, 0)$ is $(0, -1)$. -/
theorem lienardField_cubic :
    lienardField (fun x => x ^ 3 - x) (by fun_prop : ContDiff ℝ 1 fun x : ℝ => x ^ 3 - x).contDiffOn
      (by norm_num) !₂[1, 0] = !₂[0, -1] := by
  ext i
  fin_cases i <;> simp [lienardField]

end MathlibExtTest.Dynamics.LienardSystem
