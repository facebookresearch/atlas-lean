/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.VariationInformationEquality

open InformationTheory.VariationInformation Finset

-- A constant-output channel can only preserve TV-information if the original table factors.
example (P : Bool → Bool → ℝ) := by
  let K := fun (_ : Bool) (_ : Unit) => (1:ℝ)
  have h := variation_information_equality P K (by intro y z; norm_num [K]) (by simp [K])
  exact h.2.1
