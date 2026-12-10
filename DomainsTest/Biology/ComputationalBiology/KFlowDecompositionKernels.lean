/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.KFlowDecompositionKernels

open MetaMathlibExt.ComplexityTheory
open WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted

-- A decision problem is in coNP/poly exactly when its complement is in NP/poly.
example (L : DecisionProblem) : L ∈ coNPPoly ↔ Lᶜ ∈ NPPoly :=
  Iff.rfl
