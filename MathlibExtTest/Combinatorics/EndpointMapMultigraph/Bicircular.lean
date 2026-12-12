/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.EndpointMapMultigraph.Bicircular

open Finset EndpointMapMultigraph.Bicircular

-- Labels 0 and 1 are loops at different vertices, joined by edge 2. Labels 3,4,5 are
-- parallel edges from 2 to 3. Vertex 4 is isolated, including in the full graph.
private abbrev a : Fin 6 → Fin 5 := fun e => if e = 1 then 1 else if e.val < 3 then 0 else 2
private abbrev b : Fin 6 → Fin 5 := fun e => if e = 0 then 0 else if e.val < 3 then 1 else 3

-- A graph loop is not a loop of the bicircular matroid. Two parallel edges can use opposite
-- ends; selecting the same end for both is not a valid certificate.
example : check a b {0} = true ∧ check a b {3, 4} = true ∧ verify a b {3, 4} {4} = true ∧
    verify a b {3, 4} ∅ = false := by decide +kernel

-- Each separate loop is allowed, but joining their components creates a loose handcuff:
-- even the joining bridge is essential to the minimal dependence. Three parallels form a
-- theta circuit. In both cases there are only three labels on five ambient vertices.
example : check a b {0, 1} = true ∧ circuitCheck a b {0, 1, 2} = true ∧
    circuitCheck a b {3, 4, 5} = true ∧ circuitCheck a b univ = false := by decide +kernel

example : (matroid a b).IsCircuit ({0, 1, 2} : Finset (Fin 6)) :=
  (circuitCheck_spec ..).mp (by decide +kernel)

-- On the full graph both nontrivial components are cyclic; the isolate subtracts one from
-- the rank. In the restriction to edge 2 and one parallel edge, all three components are trees.
example : rankEval a b univ = 4 ∧ rankEval a b {2, 3} = 2 ∧ rankEval a b ∅ = 0 ∧
    check a b {0, 1, 3, 4} = true := by decide +kernel

example : (matroid a b).eRk (univ : Finset (Fin 6)) = 4 := by
  rw [← rankEval_spec a b]; exact_mod_cast (show rankEval a b univ = 4 by decide +kernel)

-- Two distinct loops at the same vertex form a tight handcuff, although each label alone
-- would be an independent one-cycle component. The empty graph on the empty carrier is valid.
example : circuitCheck (fun _ : Fin 2 => (0 : Fin 1)) (fun _ => 0) univ = true ∧
    check (id : Fin 0 → Fin 0) id ∅ = true := by decide +kernel

-- Four labels on three support vertices: subdivide one path of a triple-parallel theta.
-- The fifth label attaches a leaf. It preserves the edge surplus and connectivity but
-- destroys minimal dependence: the degree condition in the core theorem is necessary.
private abbrev ta : Fin 5 → Fin 4 := fun i => if i = 3 then 2 else if i = 4 then 1 else 0
private abbrev tb : Fin 5 → Fin 4 := fun i => if i = 2 then 2 else if i = 4 then 3 else 1
private abbrev theta : Finset (Fin 5) := {0,1,2,3}
example : (matroid ta tb).IsCircuit theta ∧ ¬(matroid ta tb).IsCircuit (univ : Finset (Fin 5)) :=
  ⟨(circuitCheck_spec ..).mp (by decide +kernel), fun h => by
    have eq := (circuitCheck_spec ..).mpr h
    exact (by decide +kernel : circuitCheck ta tb univ ≠ true) eq⟩
example : theta.card = (EndpointMapMultigraph.support ta tb theta).ncard + 1 ∧
    ∀ v ∈ EndpointMapMultigraph.support ta tb theta,
      2 ≤ EndpointMapMultigraph.degreeWithin ta tb theta v :=
  ((circuit_iff_bicyclic_core ta tb theta).mp ((circuitCheck_spec ..).mp (by decide +kernel))).2
