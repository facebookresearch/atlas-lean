/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.MegastarMoranAmplifiers

@[expose] public section

namespace DomainsTest.Biology.PopulationDynamics.Megastar

open Domains.Biology.PopulationDynamics.Megastar
open Domains.Biology.Ecology.BdDbMoran (bdWeight)
open Domains.Biology.Ecology.MoranAmplifierBounds (adjWeight)
open Domains.Biology.Ecology.DeathBirthMoran (fitness)

-- At k = 1 the sole clique vertex points to the centre, not to itself or the feeder.
example : outNeighbors (.clique 0 0 : Vertex 1 1 1) = {.centre} := by decide

-- Two disjoint branches: the centre has six children, while a clique vertex has two.
example : Fintype.card (Vertex 2 2 3) = 13 := by rw [card_vertex]

example : (outNeighbors (.centre : Vertex 2 2 3)).card = 6 := by decide

example : outNeighbors (.clique 1 0 : Vertex 2 2 3) = {.centre, .clique 1 1} := by decide

example : ¬ Adj (.feeder 0 : Vertex 2 2 3) (.clique 1 0) := by decide

-- A reservoir mutant always sends its offspring to its own feeder if chosen to reproduce.
example (r : ℝ) (i : Fin 2) (x : Fin 3) :
    let u : Vertex 2 2 3 := .reservoir i x
    bdWeight (adjWeight Adj) r {u} u (.feeder i) = r / ∑ w, fitness r {u} w := by
  dsimp only
  rw [reproductionWeight]
  simp [Adj, outNeighbors, fitness]

-- The reverse edge is absent, irrespective of the mutant set or fitness.
example (S : Finset (Vertex 2 2 3)) (r : ℝ) :
    bdWeight (adjWeight Adj) r S (.feeder 0) (.reservoir 0 0) = 0 := by
  have h : ¬ Adj (.feeder 0 : Vertex 2 2 3) (.reservoir 0 0) := by decide
  simp only [reproductionWeight, h, ↓reduceIte]

end DomainsTest.Biology.PopulationDynamics.Megastar
