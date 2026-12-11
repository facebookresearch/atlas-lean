/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.AcyclicAgreementForestApprox

open Phylogenetics.AgreementForest
open MathlibExt.Biology.Phylogenetics.TreeCount

-- Both drawings use each of the five labels once.
example : witnessTrees.1.drawing.leaves = (Finset.univ : Finset (Fin 5)).val ∧
    witnessTrees.2.drawing.leaves = (Finset.univ : Finset (Fin 5)).val := by decide

-- The edge cut retains the cherry; deleting its parent separates both children.
example : cutAbove 2 witnessForest = [.leaf 0, .fork 2 (.leaf 1) (.leaf 2),
    .fork 1 (.leaf 3) (.leaf 4)] := rfl

example : deleteVertices {2} witnessForest = [.leaf 0, .leaf 1, .leaf 2,
    .fork 1 (.leaf 3) (.leaf 4)] := rfl

-- A component root has no edge above it. Vertex deletion does not have this limitation.
example : cutAbove 0 witnessForest = witnessForest := rfl

example : (deleteVertices {0} witnessForest).length = 3 := rfl

-- Nested marked forks each contribute exactly one cut, even at the root.
example : splitForks {0, 2} witnessForest = [.leaf 2, .leaf 0, .leaf 1,
    .fork 1 (.leaf 3) (.leaf 4)] := rfl

-- Incident deletion costs an extra component for the non-root fork in this feedback set.
example : (deleteVertices {1, 2} witnessForest).length = 5 ∧
    (splitForks {1, 2} witnessForest).length = 4 := by decide

example : splitForks ∅ witnessForest = witnessForest := rfl
