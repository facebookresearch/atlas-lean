/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoRankMiddleExposureGap
import Mathlib.Tactic

-- Enumerate three independent draws with four tickets per draw. Sort actual
-- reports; compare the midpoint lottery with both extreme-rank symmetrizations.
private def symbol (i : ℕ) := if i=0 then 0 else if i=3 then 2 else 1
private def report (i j k rank : ℕ) :=
  let a := symbol i; let b := symbol j; let c := symbol k
  let lo := min a (min b c); let hi := max a (max b c)
  if rank=0 then lo else if rank=2 then hi else a+b+c-lo-hi
private def hits (rank target : ℕ) := ((List.range 64).filter fun w =>
  report (w%4) ((w/4)%4) (w/16) rank=target).length

example : hits 0 1=26 ∧ hits 2 1=26 ∧ hits 1 1=44 ∧ hits 0 0=hits 2 2 ∧ hits 1 0=hits 1 2 := by
  decide
