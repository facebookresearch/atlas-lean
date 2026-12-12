/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.FormulaLeafPairInteractionCensus
public meta import MathlibExt.Complexity.FormulaLeafPairInteractionCensus

open LeafInteraction Tree
#guard profile (gate (· && ·) (leaf false) (leaf false)) == (false,0,1)
#guard profile (gate xor (leaf false) (leaf false)) == (false,2,0)
#guard profile (gate (· && ·) (gate (· && ·) (leaf false) (leaf false)) (leaf true)) == (false,0,1)
