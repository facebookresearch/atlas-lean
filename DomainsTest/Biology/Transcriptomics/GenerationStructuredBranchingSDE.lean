/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Transcriptomics.GenerationStructuredBranchingSDE

open WantedExt.Biology.GenerationStructuredBranchingSDEWanted

-- Cells are binary ancestry paths, with the most recent daughter index first.
example : Cell = List Bool :=
  rfl

-- Gene-expression states are points of a Euclidean space.
example (g : ℕ) : State g = EuclideanSpace ℝ (Fin g) :=
  rfl
