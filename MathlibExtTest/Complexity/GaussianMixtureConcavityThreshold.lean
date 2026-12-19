/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianMixtureConcavityThreshold
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example (c v : ℝ) (pv : 0 < v) (gap : v < c ^ 2) :
    ∃ p : Bool → ℝ, ((∀ i, 0 ≤ p i) ∧ ∃ i, 0 < p i) ∧
      ¬ConcaveOn ℝ Set.univ (fun t => log (∑ i : Bool,
        p i * exp (-((t - (if i then c else -c)) ^ 2) / (2 * v)))) := by
  by_contra! all
  have h := (gaussian_mixture_concavity_threshold (fun i : Bool => if i then c else -c) v pv).2
  have e := h.mp (fun p ok => all p ok) true false
  norm_num at e; nlinarith only [e, gap]
