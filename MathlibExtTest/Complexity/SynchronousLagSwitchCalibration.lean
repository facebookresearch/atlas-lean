/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SynchronousLagSwitchCalibration
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Expand the signs for two independent symmetric chains, before and after
-- a second common step; the shared lag induces a strictly positive covariance.
example (x y p : ℝ) (hx : x∈Set.Ioo (0:ℝ) 1) (hy : y∈Set.Ioo (0:ℝ) 1)
    (hp : p∈Set.Ioo (0:ℝ) 1) :
    let E := fun t (f : ℝ → ℝ) => ((1+t)*f 1+(1-t)*f (-1))/2
    let one := E x fun a => E y fun b => a*b
    let two := E x fun a => E y fun b => E x fun c => E y fun d => a*b*c*d
    let mean := fun t => p*E t id+(1-p)*E t (fun a => E t fun b => a*b)
    0<p*one+(1-p)*two-mean x*mean y := by
  intro E one two mean
  have h : p*one+(1-p)*two-mean x*mean y=p*(1-p)*(x*(1-x))*(y*(1-y)) := by
    dsimp only [E,one,two,mean,id]; ring
  rw [h]; exact mul_pos (mul_pos (mul_pos hp.1 (sub_pos.mpr hp.2))
    (mul_pos hx.1 (sub_pos.mpr hx.2))) (mul_pos hy.1 (sub_pos.mpr hy.2))
