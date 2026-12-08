/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Packing `k² + 1` squares in the unit square (Erdős Problem 106)

This module re-exports the proved statement `squarePackingConjecture_refuted`, and the definitions
`rotatedSquare`, `unitSquare` and `squarePackingConjecture` that moved with it, from
`MathlibExt.Geometry.SquarePackingSideSumErdosProblem106Wanted`, along with its other import
`Batteries.Util.ProofWanted`.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.SquarePackingSideSumErdosProblem106Wanted
