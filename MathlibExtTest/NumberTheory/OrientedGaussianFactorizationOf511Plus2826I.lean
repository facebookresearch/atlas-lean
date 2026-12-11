/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OrientedGaussianFactorizationOf511Plus2826I

open MetaMathlibExt

example : (⟨511,2826⟩ : GaussianInt) = (⟨1,4⟩ : GaussianInt) * ⟨2,-5⟩ * ⟨40,123⟩ :=
  oriented_gaussian_factorization_of_511_plus_2826_i.1
