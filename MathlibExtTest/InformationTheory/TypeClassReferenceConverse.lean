/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.TypeClassReferenceConverse

open InformationTheory

-- Both messages are mapped to the same constant binary word: there is just one occupied type.
example := (type_class_reference_converse (m := 2) (n := 3) (A := Bool) (Y := Unit) (by decide)
  (fun _ _ => false) (fun _ _ => 1) (by norm_num) (by simp) (fun _ _ => (1:ℝ)/2)
  (by norm_num) (by norm_num)).1
