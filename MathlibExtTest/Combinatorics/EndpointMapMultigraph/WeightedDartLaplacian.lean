/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.EndpointMapMultigraph.WeightedDartLaplacian

/-!
# Tests for the weighted dart Laplacian
-/

namespace EndpointMapMultigraphWeightedDartLaplacianTest

open EndpointMapMultigraph

#check @laplacian_dart_apply
#check @laplacian_dart_eq_diagonal_sub
#check @posSemidef_laplacian_dart
#check @laplacian_dart_mulVec_eq_zero_iff
#check @rank_laplacian_dart_add_card_connectedComponent
#check @ker_mulVecLin_laplacian_dart

end EndpointMapMultigraphWeightedDartLaplacianTest
