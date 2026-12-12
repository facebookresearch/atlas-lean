/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianIntervalEnvelopePrice
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory Set

example (a b : ℝ) (ab : a<b) (q : ℝ → ℝ) (hq : Integrable q) (pos : ∀ x,0≤q x)
    (one : (∫ x,q x)=1) : ¬∀ u∈Icc a b,∀ x,gaussianPDFReal u 1 x≤q x := by
  intro h; obtain ⟨_,_,_,_,all⟩ := gaussian_interval_envelope_price a b ab.le
  have le := (all q ⟨hq,pos,one⟩ 1 (fun u hu x => by simpa using h u hu x)).1
  linarith only [le,mul_pos (sub_pos.mpr ab) (gaussianPDFReal_pos 0 1 0 one_ne_zero)]
