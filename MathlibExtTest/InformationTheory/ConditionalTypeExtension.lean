/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ConditionalTypeExtension

open InformationTheory Finset Real

-- A context can have no occurrences; its conditional count fluctuation is zero.
example := conditional_type_extension (fun a : Bool => if a then 0 else 2) (n := 2)
  (by decide) (by decide) (fun _ => (1:ℝ)/2) (fun (_ : Bool) (_ : Bool) => (1:ℝ)/2)
  (by norm_num) (by norm_num)
