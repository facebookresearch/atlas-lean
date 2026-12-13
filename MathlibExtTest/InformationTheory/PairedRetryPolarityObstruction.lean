/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PairedRetryPolarityObstruction
import Mathlib.Tactic

open InformationTheory Finset

-- Even perfectly paired schedules fail for rates 1/2 and 3/4, regardless of pair order.
example (n : ℕ) (pos : 0<n) (e : ℕ → Bool) :
    let cost := fun a b : ℝ => ∑ k∈range n,a^k*b^k*(1+if e k then a else b)
    (∑ k∈range n,(3/8:ℝ)^k*(13/8)) < max (cost (1/2) (3/4)) (cost (3/4) (1/2)) := by
  intro cost
  have h := (paired_retry_polarity_obstruction (1/2) (3/4) (by norm_num) n id id e
    (fun k _ => by change k+k=2*k; omega)).2 pos (by norm_num)
  convert h using 1 <;> norm_num [cost]
