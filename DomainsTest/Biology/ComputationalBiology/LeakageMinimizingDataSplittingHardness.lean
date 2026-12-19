/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.Basic
import Domains.Biology.ComputationalBiology.LeakageMinimizingDataSplittingHardness

/-!
# Tests for the NP-hardness of leakage-minimizing data splitting

Instances of `dataSAILDec_npHard` for fixed numbers of folds, entity types and classes, and the
transfer of NP-hardness along a polynomial-time many-one reduction to another problem.
-/

namespace DomainsTest.Biology.ComputationalBiology.LeakageMinimizingDataSplittingHardness

open Domains.Biology.ComputationalBiology.LeakageMinimizingDataSplitting
open WantedExt.Biology.ComputationalBiology.LeakageMinimizingDataSplittingWanted

-- Two folds, one entity type and one class: the smallest case of the theorem.
example : Cslib.Complexity.NPHard (dataSAILDec 2 1 1) :=
  dataSAILDec_npHard 2 1 1 le_rfl le_rfl le_rfl

-- The usual train / validation / test split into three folds, with two entity types (such as
-- proteins and compounds) and two classes.
example : Cslib.Complexity.NPHard (dataSAILDec 3 2 2) :=
  dataSAILDec_npHard 3 2 2 (by decide) (by decide) (by decide)

-- NP-hardness transfers to every problem that the DataSAIL decision problem reduces to.
example (L : MetaMathlibExt.ComplexityTheory.DecisionProblem)
    (h : Cslib.Complexity.PolyManyOneRed (dataSAILDec 5 1 3) L) : Cslib.Complexity.NPHard L :=
  Cslib.Complexity.NPHard.of_polyManyOneRed (dataSAILDec_npHard 5 1 3 (by decide) le_rfl
    (by decide)) h

end DomainsTest.Biology.ComputationalBiology.LeakageMinimizingDataSplittingHardness
