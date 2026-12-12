/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.LocalPackingRatio

open InformationTheory Finset

-- The theorem supplies an actual coarse-ball center, not merely a supremum.
example {X : Type*} [PseudoMetricSpace X] [DecidableEq X] (A : Finset X) (ha : A.Nonempty) :=
  (local_packing_ratio A ha 2 (by norm_num)).2.1
