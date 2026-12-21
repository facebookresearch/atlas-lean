/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MovingAverageInnovationRisk
import Mathlib.Tactic

open Finset InformationTheory

-- At coefficient -1 and history length two, every optimal unit-target report
-- starts with coefficient 2/3 and attains residual variance 1/3.
example :
    let L : List ℝ → ℝ → ℝ := List.rec (fun z => z^2)
      (fun a _ tail z => (z - a)^2 + tail (a : ℝ))
    (∃ l, l.length = 2 ∧ L l 1 = 1 / 3) ∧
      (∀ a : ℝ, ∀ l : List ℝ, l.length = 1 → L (a :: l) 1 = 1 / 3 → a = 2 / 3) := by
  intro L
  have cert := moving_average_innovation_risk (-1)
  have hit := (cert.1 2 1).1
  constructor
  · norm_num [sum_range_succ] at hit
    exact hit
  · intro a l len h
    have e := cert.2.1 1 1 a l len
    norm_num [sum_range_succ] at e
    exact e h
