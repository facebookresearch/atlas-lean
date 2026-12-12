/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FisherScoreProcessing

open InformationTheory Finset Real

-- A fair-noise channel outputs a bit independently of the input for every parameter.
example (p : ℝ → Bool → ℝ) (t : ℝ) (v : Bool → ℝ) (hp : ∀ s x, 0 < p s x)
    (pn : ∀ s, ∑ x, p s x = 1) (dp : ∀ x, HasDerivAt (fun s => p s x) (v x) t) :=
  (fisher_score_processing p (fun _ _ : Bool => (1 : ℝ) / 2) t v hp pn dp
    (by norm_num) (by norm_num) (by intro y; rw [← sum_mul,pn]; norm_num)).2.2
