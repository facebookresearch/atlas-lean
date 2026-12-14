/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.QueueMergeBiasThreshold
import Mathlib.Tactic

-- Use physical queue choices, not the moments H,D. Each specified order with
-- a one-job suffix needs five left and four right choices before the drain.
private def word (p : ℚ) (long : Bool) := if long then p^5 else p^5*(1-p)^4
private def mix (w p : ℚ) (long : Bool) :=
  (1-w)*word (1/2) long+w*(word p long+word (1-p) long)/2
private def ratio (w p : ℚ) := mix w p true/mix w p false

example : ratio (1/9) (7/8)<ratio (1/16) 1 ∧ ratio (1/5) 1<ratio (16/45) (7/8) ∧
    ratio (1/5) 1=80 := by norm_num [ratio,mix,word]
