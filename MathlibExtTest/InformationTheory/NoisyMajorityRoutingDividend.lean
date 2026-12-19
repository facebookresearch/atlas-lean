/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.NoisyMajorityRoutingDividend
import Mathlib.Tactic

open InformationTheory Set

-- With first-report noise one tenth, adapting saves nine fiftieths of an inspection.
example : let q := fun x y : ℝ => x*y+(1-x)*(1-y)
    let g := fun p l h : ℝ => p*h+(1-p)*(1-l)-(h-l)/10
    let v := fun p l h : ℝ => max (max (q p l) (q p h))
      (max (g p l h) (p*l+(1-p)*(1-h)+(h-l)/10))
    max (v (1/5) (2/5) (4/5)) (max (v (2/5) (1/5) (4/5)) (v (4/5) (1/5) (2/5)))-
      max (q (1/5) (2/5)) (max (q (1/5) (4/5)) (q (2/5) (4/5)))=9/50 := by
  intro q g v
  have h := (noisy_majority_routing_dividend (1/5) (2/5) (4/5) (1/10) (by norm_num)).1
  norm_num [q,g,v] at h ⊢
