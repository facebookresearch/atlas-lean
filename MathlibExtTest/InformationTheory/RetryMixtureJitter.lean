/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RetryMixtureJitter
import Mathlib.Tactic

open Finset InformationTheory

-- Two equiprobable modes each succeed half the time and cost either one or three.
-- Redrawing the mode rather than committing saves four units of variance.
example (V : ℝ) (moment : V = 5 + 2*1*4 + (1/2)*V) : (30-4^2) - (V-4^2) = 4 := by
  let p := fun _ : Bool => (1/2 : ℝ)
  let c := fun i : Bool => if i then (3 : ℝ) else 1
  let d := fun i => (c i)^2
  let u := fun i => c i/2
  have h := retry_mixture_jitter p p c d u (by intros; norm_num [p])
    (by intros; constructor <;> norm_num [p]) (by norm_num [p]) V
  have e := (h (by norm_num [p,c,d,u]; linarith only [moment])).2.2.1
  norm_num [p,c,d,u] at e ⊢
  linarith only [e]
