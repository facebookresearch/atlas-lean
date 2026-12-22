/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MixedGammaCountCalibration
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (U V : ℝ → ℝ) (du : Differentiable ℝ U) (k a b : ℝ) (pk : 0<k) (pa : 0<a) (pb : 0<b) :
    let L := fun x y : ℝ => U x+V y-k*Real.log (1-a*x-b*y)
    let C := fun x y : ℝ => deriv (fun t => deriv (fun s => L s t) x) y
    C 0 0=6 → deriv (fun x => C x 0) 0=24 → deriv (C 0) 0=36 → k=1 ∧ a=2 ∧ b=3 := by
  intro L C f l r; have z := mixed_gamma_count_calibration U V du k a b pk pa pb
  change 0<C 0 0 ∧ deriv (fun x => C x 0) 0/(2*C 0 0)=a ∧ deriv (C 0) 0/(2*C 0 0)=b ∧
    4*(C 0 0)^3/(deriv (fun x => C x 0) 0*deriv (C 0) 0)=k at z
  rw [f,l,r] at z; norm_num at z; exact ⟨z.2.2.symm,z.1.symm,z.2.1.symm⟩
