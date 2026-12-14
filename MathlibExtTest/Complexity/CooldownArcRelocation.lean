/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CooldownArcRelocation
import Mathlib.Tactic

-- Run one complete cycle with two different starting report probabilities;
-- their affine interpolation gives the actual periodic starting marginal.
private def run (p : List ℚ) (s : ℚ) := p.foldl (fun z a =>
  let next := a*(1-z.1); (next,z.2+next)) (s,0)
private def total (p : List ℚ) := let a := (run p 0).1; let b := (run p 1).1
  (run p (a/(1+a-b))).2
private def book (i : ℕ) : List ℚ := [3/4]++List.replicate (2*i) (1/2)++[2/3]++
  List.replicate (2*(2-i)+1) (1/2)

example : total (book 0)=5/2 ∧ total (book 1)=327/130 ∧ total (book 2)=197/78 := by
  norm_num [total,book,run,List.foldl,List.replicate_succ]
