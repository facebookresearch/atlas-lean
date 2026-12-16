/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ConditionalFDivergence

open InformationTheory MathlibExt.InformationTheory.FDivergence

-- Identical rows may assign zero mass; in that case a full-support hypothesis is unnecessary.
example (π : PMF Bool) (K : Bool → PMF Bool) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) :=
  conditional_fDiv_mixture π K K hf (fun _ _ _ h => h)
