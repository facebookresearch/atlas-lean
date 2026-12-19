/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.WalkDoublingInformation

open InformationTheory.WalkDoubling Finset

-- Two and four steps: the earlier endpoint can already equal zero. Its count can be 0, 1, 2.
example : (9/128 : ℝ) ≤ InformationTheory.mutualInfo (walkJoint 2) :=
  walk_doubling_information 2 (by decide)
