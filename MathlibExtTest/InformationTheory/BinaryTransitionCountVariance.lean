/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryTransitionCountVariance
import Mathlib.Tactic

open InformationTheory

-- Five neighboring transitions at bias 1/4 have variance 99/64, strictly more than
-- the 75/64 that treating those transition indicators as independent would predict.
example : let p : ℝ := 1/4
    let E : ℕ → ℝ → ℝ × ℝ := Nat.rec (fun x => (x^2,x^2)) (fun _ prev x =>
      ((1-p)*(prev x).1 + p*(prev (x+1)).2, (1-p)*(prev (x+1)).1 + p*(prev x).2))
    let q := (1-p)*(E 5 (-(5*(3/8)))).1 + p*(E 5 (-(5*(3/8)))).2
    q = 99/64 ∧ 75/64 < q := by
  intro p E q
  have h := (binary_transition_count_variance p 3).2
  let m := 2*p*(1-p)
  have hm : m = 3/8 := by norm_num [m,p]
  change (1-p)*(E 5 (-((((3:ℕ):ℝ)+2)*m))).1 + p*(E 5 (-((((3:ℕ):ℝ)+2)*m))).2 = _ at h
  change _ = (2*(((3:ℕ):ℝ)+2)-1)*m-(3*(((3:ℕ):ℝ)+2)-2)*m^2 at h
  rw [hm] at h
  have equal : q = 99/64 := by convert h using 1 <;> norm_num [q]
  exact ⟨equal, by rw [equal]; norm_num⟩
