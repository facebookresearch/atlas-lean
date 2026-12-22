/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThinnedBatchHoleTransition
import Mathlib.Tactic

-- The two endpoint populations below lose different original batch sizes.
-- Calculate all positive observed frequencies by independent slot retention
-- and normalization. A higher-retention population with all three sizes present
-- reproduces each conditioned histogram even though the raw nonempty rates differ.
example :
    let raw := fun (p q r t : ℚ) =>
      (p*t+2*q*t*(1-t)+3*r*t*(1-t)^2, q*t^2+3*r*t^2*(1-t),r*t^3)
    let keep := fun (v : ℚ × ℚ × ℚ) => v.1+v.2.1+v.2.2
    let read := fun (v : ℚ × ℚ × ℚ) => (v.1/keep v,v.2.1/keep v,v.2.2/keep v)
    let f := raw (1/2) 0 (1/2) (1/2); let g := raw 0 (1/2) (1/2) (1/2)
    read f=read (raw (7/11) (3/11) (1/11) 1) ∧
      read g=read (raw (7/13) (5/13) (1/13) 1) ∧
        keep f<1 ∧ keep g<1 ∧ (f.2.1/f.2.2)^2<3*(f.1/f.2.2) ∧
          3*(g.1/g.2.2)<(g.2.1/g.2.2)^2 := by norm_num
