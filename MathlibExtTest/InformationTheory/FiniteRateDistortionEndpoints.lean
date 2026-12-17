/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FiniteRateDistortionEndpoints

open InformationTheory
open scoped NNReal ENNReal

-- No positivity of individual source masses is assumed.
example (p : PMF Bool) :
    finiteRateDistortion p (fun x y => if x = y then 0 else 1) 0 =
      ENNReal.ofReal (shannonEntropy p) := by
  simpa using (finiteRateDistortion_endpoints (Y := Bool) p).1
    (fun x y => if x = y then 0 else 1) 0 (by simp) (by intro x y h; simp [h])

-- The constant-reconstruction endpoint includes equality, even if distortion is constant zero.
example (p : PMF Bool) : finiteRateDistortion p (fun _ (_ : Unit) => 0) 0 = 0 :=
  (finiteRateDistortion_endpoints p).2 _ () 0 (by simp)
