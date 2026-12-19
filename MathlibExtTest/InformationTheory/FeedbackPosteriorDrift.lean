/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FeedbackPosteriorDrift

open InformationTheory

-- An encoder is allowed to pool several messages at one input, even with zero prior masses.
example (p : Bool → ℝ) (hp : ∀ i, 0 ≤ p i) (pn : ∑ i, p i = 1) :=
  feedback_posterior_drift p (fun _ => false) (fun x y : Bool => if y = x then 1 else 0)
    hp pn (by intros; split <;> norm_num) (by simp)
