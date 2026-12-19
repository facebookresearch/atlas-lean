/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.AdjacencyForestDP

/-! # Boundary and event tests for adjacency forests -/

open Phylogenetics.AdjacencyForest

def x (p : List Bool) : GeneAddress := ⟨0, p⟩
def y (p : List Bool) : GeneAddress := ⟨1, p⟩

def small (a b : GeneTree) (obs : List (GeneAddress × GeneAddress)) : GeneData :=
  ⟨.nil, [([], a), ([], b)], obs⟩

-- The observed adjacency is unordered, including in the distinct-label check.
def tips := small .extant .extant [(y [], x [])]

example : decoCosts tips 2 3 (x []) (y []) = (⊤, 0) := by decide
example : decoCosts (small .extant .extant []) 2 3 (x []) (y []) = (0, ⊤) := by decide
example : forestCost? tips 2 3 [⟨(x [], y []), .extant⟩] = some 0 := by decide
example : forestCost? tips 2 3 [] = none := by decide
example : forestCost? tips 2 3 [⟨(x [], y []), .extant⟩, ⟨(y [], x []), .extant⟩] = none := by
  decide

-- Both loss cases give (0,0) but their admissible leaf events differ.
example : decoCosts (small .loss .extant []) 2 3 (x []) (y []) = (0, 0) := by decide
example : forestCost? (small .loss .extant []) 2 3 [⟨(x [], y []), .geneLoss⟩] = some 0 := by
  decide
example : forestCost? (small .loss .loss []) 2 3 [⟨(x [], y []), .geneLoss⟩] = none := by decide
example : forestCost? (small .loss .loss []) 2 3 [⟨(x [], y []), .adjacencyLoss⟩] = some 0 := by
  decide

-- A gain between siblings is free; one between a root and a copy in its species is paid.
def dup := GeneTree.duplication .extant .extant

example : forestCost? (small dup .extant [(x [false], x [true])]) 2 3
    [⟨(x [false], x [true]), .extant⟩] = some 0 := by decide
example : forestCost? (small dup .extant [(x [false], y [])]) 2 3
    [⟨(x [false], y []), .extant⟩] = some 2 := by decide

-- At a double duplication, one crossed joint event transmits both observed edges for free.
def crossed := small dup dup [(x [false], y [true]), (x [true], y [false])]

example : decoCosts crossed 2 3 (x []) (y []) = (4, 0) := by decide
example : forestCost? crossed 2 3 [⟨(x [], y []), .joint true .extant .extant⟩] = some 0 := by
  decide
example : forestCost? crossed 2 3 [⟨(x [], y []), .joint false .extant .extant⟩] = none := by
  decide

-- Check every row of the printed D12 table in isolation. The four mask bits, from high
-- to low, are aa, bb, ab, ba. Unequal gain and break costs distinguish the event charges.
example : (List.range 16).map (fun mask =>
    let forced (bit : ℕ) : Costs := if mask.testBit bit then (⊤, 0) else (0, ⊤)
    decoCosts.jointCost 2 3 (forced 3) (forced 2) (forced 1) (forced 0)) =
      [6, 3, 3, 0, 3, 5, 5, 2, 3, 5, 5, 2, 0, 2, 2, 4] := by decide

-- Speciation with one observed child separates the gain and break costs.
def split := GeneTree.speciation .extant .extant
def splitData : GeneData :=
  ⟨.node () .nil .nil, [([], split), ([], split)], [(x [false], y [false])]⟩

example : decoCosts splitData 2 3 (x []) (y []) = (2, 3) := by decide
example : forestCost? splitData 2 3 [⟨(x [], y []), .speciation .extant .breakage⟩] = some 3 := by
  decide
example : forestCost? splitData 2 3 [⟨(x [], y []), .speciation .extant .extant⟩] = none := by
  decide
example : (small split .extant []).reconciled = false := by decide

-- The disputed absent-state entry already differs in the s subproblem, before the
-- speciation cases propagate the discrepancy to the common roots.
set_option maxRecDepth 8192 in
example : decoCosts crossingData 1 1 (x [false]) (y [false]) = (3, 2) := by decide +kernel
