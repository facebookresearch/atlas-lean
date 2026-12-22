/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.BivariateFirstPassageIntegralEq

open Set MeasureTheory BivariateFirstPassage

-- A path below the threshold never contributes, including at the origin.
example (ω : Unit) : passageTime (fun _ _ => (0, 0)) 1 ω = -1 := by
  simp [passageTime, hittingAfter]

-- The second coordinate need not be zero at the first passage of the first.
example (ω : Unit) (S : ℝ) (hS : 0 < S) : passageTime (fun t _ => (t, 7)) S ω = S := by
  have h : {i : ℝ | 0 ≤ i ∧ i ∈ Ici S} = Ici S := by
    ext i
    exact ⟨fun hi => hi.2, fun hi => ⟨hS.le.trans hi, hi⟩⟩
  classical
  have hex : ∃ j : ℝ, 0 ≤ j ∧ j ∈ Ici S := ⟨S, hS.le, le_rfl⟩
  change (if ∃ j : ℝ, 0 ≤ j ∧ j ∈ Ici S then ↑(sInf {i : ℝ | 0 ≤ i ∧ i ∈ Ici S} : ℝ)
    else (⊤ : WithTop ℝ)).untopD (-1) = S
  rw [ite_eq_left hex, WithTop.untopD_coe, h, csInf_Ici]
