/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.IsingMeanFieldUpdate

open InformationTheory Real

-- With no interactions, an external field alone determines the best Bernoulli bias.
example := (ising_mean_field_update (fun _ _ : Unit => (0:ℝ)) (by simp) (by simp)
  (fun _ => 2) (fun _ => 0) (by simp)).1 () 1 (by simp)
