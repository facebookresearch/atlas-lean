/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.UniformPriorRiskBound

open InformationTheory Real MeasureTheory

-- An experiment with one constant outcome has a uniform risk of at least the squared radius.
example (a : ℝ) (ha : 0 < a) (T R : ℝ) (bd : ∀ t ∈ Set.Icc (-a) a, (T - t)^2 ≤ R) :
    a^2 ≤ R := by
  have h := uniform_prior_risk_bound (I := Unit) a ha (fun _ _ => 1) (fun _ _ => 0)
    (fun _ t => hasDerivAt_const t 1) (fun _ => continuous_const) (by simp) (fun _ => T) R
    (fun t ht => by simpa using bd t ht)
  simpa using h
