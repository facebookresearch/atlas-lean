/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PairedTickCarryMirror
import Mathlib.Tactic

open InformationTheory

-- A twin with a different central rate cannot survive the odd-length outer-covariance audit.
example :
    let odd := fun p : ℝ => p*(1-p)+(1-p)*p
    let lag := fun p q b : ℝ => odd p*odd q*b/(4*p*q)
    let mid := fun p : ℝ => (1-p)^2+p^2-odd p
    lag (3/4) (3/4) (mid (1/4)*(1-2*(1/4))) ≠ lag (1/2) (1/2) (mid (5/8)*(1-2*(5/8))) := by
  have h := @paired_tick_carry_mirror (3/4) (1/4) (3/4) (1/2) (5/8) (1/2)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
  dsimp only
  intro e
  have eqs := h.2.1.mp ⟨by norm_num,e⟩
  norm_num at eqs
