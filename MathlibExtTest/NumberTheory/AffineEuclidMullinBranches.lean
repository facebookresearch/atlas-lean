/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AffineEuclidMullinBranches

open MetaMathlibExt

example : {q : ℕ | q.Prime ∧ q ∣ [2,3,7,43].prod+1} = {13,139} :=
  affine_euclid_mullin_branches.2.2.2.1
