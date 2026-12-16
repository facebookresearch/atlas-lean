/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BoundedDensityDivergences

open InformationTheory Real

-- The weights need not themselves sum to one.
example (w f g : Bool → ℝ) (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 1 ≤ f x ∧ f x ≤ 2)
    (hg : ∀ x, 1 ≤ g x ∧ g x ≤ 2) (hp : ∑ x, w x*f x = 1) (hq : ∑ x, w x*g x = 1) :=
  (bounded_density_divergences w f g hw zero_lt_one hf hg hp hq).2.1
