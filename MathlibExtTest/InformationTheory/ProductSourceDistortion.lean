/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ProductSourceDistortion

open InformationTheory
open scoped NNReal

-- With two lossless bit targets, the product statement specializes to total Hamming error.
example (p q : PMF Bool) (k : ℝ) := product_source_distortion p q
  (fun i : Bool × Bool => if i.1 = i.2 then (0 : ℝ≥0) else 1)
  (fun i : Bool × Bool => if i.1 = i.2 then (0 : ℝ≥0) else 1) 0 k
