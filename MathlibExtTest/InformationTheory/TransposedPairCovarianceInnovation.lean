/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TransposedPairCovarianceInnovation
import Mathlib.Tactic

open Finset InformationTheory

-- With three matched observations, one mandatory random swap removes
-- the expected cross-total completely, whatever the centered columns.
example (x y : Fin 3 → ℝ) (cx : ∑ i, x i = 0) (cy : ∑ i, y i = 0) :
    (∑ i,∑ j,if i=j then 0 else ∑ k,x k*y (Equiv.swap i j k))=0 := by
  have h := (transposed_pair_covariance_innovation x y cx cy (by decide)).2.1
  norm_num at h; linarith only [h]
