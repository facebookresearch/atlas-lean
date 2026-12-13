/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PairedStoplossSecantFloor
import Mathlib.Tactic

open InformationTheory

-- The worst mass pair is (.2,.8), not (.2,.9), despite monotonicity of both readings.
example (p q : ℝ) (lo : 1/5≤p) (grow : p<q) (hi : q≤9/10) :
    let A := fun x : ℝ => max (3/5-x) 0; let B := fun x : ℝ => max (x-2/5) 0
    max (A p-A q) (B q-B p)/(q-p)=2/3 ↔ p=1/5 ∧ q=4/5 := by
  intro A B
  have h := (paired_stoploss_secant_floor 1 1 (1/5) (9/10) (2/5) (3/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by constructor <;> norm_num)).2
    p q lo grow hi
  norm_num [A,B] at h ⊢; exact h
