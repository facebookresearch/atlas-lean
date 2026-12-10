/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ParametricFisherDivergences

open InformationTheory Real

-- A constant positive law has zero Fisher information, with both limits still defined.
example := parametric_fisher_divergences (fun (_ : ℝ) (_ : Bool) => (1:ℝ)/2)
  (fun _ => 0) (by norm_num) (by norm_num) (by norm_num) (fun _ => hasDerivAt_const 0 _)
