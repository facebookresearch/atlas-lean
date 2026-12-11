/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.LinearSourceCompression
import Mathlib.Algebra.Field.ZMod

open InformationTheory

-- One binary measurement of a two-letter binary word under the point mass at zero.
example := linear_source_compression (F := ZMod 2) 2 1 (fun x => if x = 0 then 1 else 0)
  (by intro x; split <;> norm_num) (by simp) (by norm_num : (0:ℝ) < 1/2)
