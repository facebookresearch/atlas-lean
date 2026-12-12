/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FordAlphaModel
import Mathlib.Tactic.NormNum

/-!
# Ford alpha model tests

* The initial tree `T₂` is one cherry and no pitchfork, with three edges: the root edge and two
  pendant edges.
* Attaching leaf `3` to the root edge gives the caterpillar `((1, 2), 3)`, with one cherry and
  one pitchfork; attaching it to a pendant edge gives `((1, 3), 2)`, also with one cherry and one
  pitchfork.
* The edge weights and the limiting densities at the Yule (`α = 0`) and uniform (`α = 1 / 2`)
  models, and the degenerate comb model (`α = 1`).
-/

namespace DomainsTest.Biology.Phylogenetics.FordAlphaModel

open Domains.Biology.Phylogenetics.FordAlphaModel

example : cherryCount initTree = 1 := by decide
example : pitchforkCount initTree = 0 := by decide
example : (allEdges initTree).length = 3 := by decide
example : isPendant initTree .root = false := by decide
example : isPendant initTree (.down [false]) = true := by decide
example : isPendant initTree (.down [true, true]) = false := by decide

example : cherryCount (attach initTree .root 3) = 1 := by decide
example : pitchforkCount (attach initTree .root 3) = 1 := by decide
example : attach initTree (.down [true]) 3 = .node (.leaf 1) (.node (.leaf 2) (.leaf 3)) := by
  decide
example : pitchforkCount (attach initTree (.down [false]) 3) = 1 := by decide
example : (allEdges (attach initTree .root 3)).length = 5 := by decide

example (α : ℝ) : edgeWeight true α = 1 - α := rfl
example (α : ℝ) : edgeWeight false α = α := rfl

example : fordNu 0 = 1 / 6 := by norm_num [fordNu]
example : fordMu 0 = 1 / 3 := by norm_num [fordMu]
example : fordMu (1 / 2) = 1 / 4 := by norm_num [fordMu]
example : fordSigSq (1 / 2) = 1 / 16 := by norm_num [fordSigSq]
example : fordRho (1 / 2) = 0 := by norm_num [fordRho]
example : fordTauSq 1 = 0 := by norm_num [fordTauSq]

end DomainsTest.Biology.Phylogenetics.FordAlphaModel
