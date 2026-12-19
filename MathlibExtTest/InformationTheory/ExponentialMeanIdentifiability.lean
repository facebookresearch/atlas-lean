/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExponentialMeanIdentifiability

open InformationTheory MathlibExt.Probability.FiniteExponentialFamily

-- With the bit itself as statistic, there is no redundant direction:
-- two distinct natural parameters cannot give the same mean.
example {a b : ℝ} (ne : a ≠ b) :
    meanParameter (fun x : Bool => if x then (1:ℝ) else 0) a ≠
      meanParameter (fun x : Bool => if x then (1:ℝ) else 0) b := by
  let φ := fun x : Bool => if x then (1:ℝ) else 0
  have h := exponential_mean_identifiability φ a b
  intro same
  obtain ⟨c,hc⟩ := h.2.2.2.2.mp (h.2.2.2.1.mp same)
  have z := hc false
  have o := hc true
  simp [φ] at z o
  exact ne (by linarith)
