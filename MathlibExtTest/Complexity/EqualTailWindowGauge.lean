/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.EqualTailWindowGauge
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (r : ℝ ≃o ℝ) (a b : ℝ) (aff : ∀ t,r.symm t=a*t+b) :
    let p := fun t : ℝ => 1/(1+Real.exp (-t))
    let cost := fun (q : ℝ ≃o ℝ) (w l : ℝ) =>
      ∫ t in (0:ℝ)..l,p (q.symm t)+p (q.symm (t+w))-1
    let q := OrderIso.refl ℝ
    (∀ w ≥ 0,∀ l,(∀ x,cost q w l≤cost q w x) ↔ ∀ x,cost r w l≤cost r w x) ↔ b=0 := by
  intro p cost q
  apply (equal_tail_window_gauge q r).2.trans
  change (∀ t,r.symm (-t)= -r.symm t) ↔ b=0
  constructor
  · intro e; have h := e 0; rw [neg_zero,aff] at h; linarith only [h]
  · rintro rfl; intro t; rw [aff,aff]; ring
