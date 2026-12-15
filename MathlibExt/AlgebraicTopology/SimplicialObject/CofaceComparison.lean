/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
module

public import MathlibExt.AlgebraicTopology.SimplicialObject.CofaceComparisonCore
public import MathlibExt.AlgebraicTopology.SimplicialObject.CosimplicialCupAssociativity
public import MathlibExt.AlgebraicTopology.SimplicialObject.CofaceComparisonHomology

/-!
# Coface comparisons with their original cup and homology consequences

The generic coface comparisons, their alternating complex maps, the front/back
cup naturality and its cohomology specialization are exported together. Their
mathematical owners remain separate, so the cup owner depends on the generic
core and the homology owner depends on the cup owner.
-/
