/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.ShortestPath.LayeredMinPlus
meta import CSLibExt.Algorithms.Lean.Graph.ShortestPath.LayeredMinPlus
meta import CSLibExt.Algorithms.Lean.Graph.ShortestPath.FloydWarshall.Basic

/-!
# Tests for the three-layer product graph

Check every edge of a six-vertex graph, then compute its shortest distances independently
with Floyd–Warshall: a negative optimum among two possible routes, a single finite route,
and unreachable endpoints. Also check the empty graph and use the public theorem as a client.
-/

set_option autoImplicit false

namespace CSLibExtTest.Algorithms.Lean.Graph.ShortestPath.LayeredMinPlusTests

open Cslib.Algorithms.Lean.Matrix Cslib.Algorithms.Lean.FloydWarshall

private def A : Matrix (Fin 2) (Fin 2) (MinTropical (WithTop Int)) :=
  Matrix.of fun i j => MinTropical.trop <|
    if i = 1 then ⊤ else if j = 0 then -5 else 2

private def B : Matrix (Fin 2) (Fin 2) (MinTropical (WithTop Int)) :=
  Matrix.of fun i j => MinTropical.trop <|
    if j = 0 then (if i = 0 then -1 else 0) else if i = 0 then ⊤ else 3

private def expectedWeight (u v : Fin 6) : WithTop Int :=
  match u.val, v.val with
  | 0, 2 => -5
  | 0, 3 => 2
  | 2, 4 => -1
  | 3, 4 => 0
  | 3, 5 => 3
  | _, _ => ⊤

-- This checks the whole adjacency matrix, including the absence of diagonal and skip edges.
example : ∀ u v : Fin 6, layeredWeight A B u v = expectedWeight u v := by decide

-- Every finite arc strictly raises the vertex label, so no cycle can use those arcs.
example : ∀ u v : Fin 6, layeredWeight A B u v ≠ ⊤ → u < v := by decide

private def empty : Matrix (Fin 0) (Fin 0) (MinTropical (WithTop Int)) :=
  Matrix.of fun i _ => Fin.elim0 i

private def checkDistances : IO Unit := do
  let dist := (floydWarshall (layeredWeight A B)).ret
  unless decide (dist 0 4 = -6 ∧ dist 0 5 = 5 ∧ dist 1 4 = ⊤ ∧ dist 1 5 = ⊤) do
    throw <| IO.userError "wrong distance in the layer-0 to layer-2 block"
  let prod i k := MinTropical.untrop ((A * B) i k)
  unless decide (prod 0 0 = -6 ∧ prod 0 1 = 5 ∧ prod 1 0 = ⊤ ∧ prod 1 1 = ⊤) do
    throw <| IO.userError "wrong min-plus product entry"
  unless decide (¬hasNegativeDiagonal dist) do
    throw <| IO.userError "unexpected negative diagonal"
  unless (floydWarshall (layeredWeight empty empty)).time.total == 0 do
    throw <| IO.userError "unexpected work for the empty graph"

#eval checkDistances

example : IsStageShortestPathWeight (layeredWeight A B) 6
    (finProdFinEquiv ((0 : Fin 3), (0 : Fin 2))) (finProdFinEquiv ((2 : Fin 3), (1 : Fin 2)))
    (MinTropical.untrop ((A * B) 0 1)) :=
  (layeredMinPlus_spec A B).2.2 0 1

end CSLibExtTest.Algorithms.Lean.Graph.ShortestPath.LayeredMinPlusTests
