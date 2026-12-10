/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Control.DiscreteReachabilityMatrix
public import MathlibExt.Analysis.Control.SingleInputStructuralControllability

/-!
# Single-input structural controllability with nodal time constants

The effective state matrix of the nodal model is `A - Matrix.diagonal p`.
Structural controllability chooses the available parameters while preserving
all a-priori-zero entries. One scalar input may drive every node.

This module re-exports the proved statement, and any definitions that moved
with it, from `MathlibExt.Analysis.Control.SingleInputStructuralControllability`, along
with its other imports `Batteries.Util.ProofWanted` and
`MathlibExt.Analysis.Control.DiscreteReachabilityMatrix`.
-/
