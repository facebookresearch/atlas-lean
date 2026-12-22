/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.UniqueSinkOutmap

open Finset SimpleGraph SimpleGraph.CubeOutmap

-- Vertices and outmaps use the low three bits, with coordinate 0 the least significant.
private abbrev V := Fin 3 → Bool
private def vertex (n : ℕ) : V := fun i => n.testBit i.val
private def vertexCode (x : V) : ℕ := (x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat
private def fromTable (L : List ℕ) (x : V) : V := vertex (L[vertexCode x]!)
private def spinner := fromTable [0, 3, 6, 1, 5, 4, 2, 7]
private def trap := fromTable [3, 6, 5, 0, 4, 1, 2, 7]
private lemma valid : USO spinner := (check_spec _).mp (by decide +kernel)

-- The unique-sink orientation is cyclic. Its global sink is 000, but these legal
-- choices return to 001 after going through 011,010,110,100,101 (all distinct).
example : Route spinner (vertex 1) [1, 0, 2, 1, 0, 2] (vertex 1) :=
  (follow_spec ..).mp (by decide +kernel)
example : (hypercubeGraph 3).IsOrientation (Arc spinner) := orientation valid
example : faceSink valid univ (vertex 0) = vertex 0 ∧
    faceSink valid {0, 1} (vertex 4) = vertex 5 := by decide +kernel
example : Route spinner (vertex 6) [1, 2] (vertex 0) := (follow_spec ..).mp (by decide +kernel)

-- A bijective outmap that orients edges consistently can still fail the face criterion.
-- The pair 001 and 100 witnesses the failure on their two-dimensional spanning face.
example : Function.Bijective trap ∧ (∀ x i, trap (CubeOutmap.flip x i) i = !(trap x i)) ∧
    (vertex 1, vertex 4) ∈ violations trap ∧ ¬USO trap := by
  refine ⟨?_, by decide +kernel, by decide +kernel, ?_⟩
  · have inj : ∀ x y : V, trap x = trap y → x = y := by decide +kernel
    exact ⟨fun _ _ => inj _ _, Finite.surjective_of_injective (fun _ _ => inj _ _)⟩
  · rw [← check_spec]; decide +kernel

-- Inheritance reads the inner sink, not a fixed arbitrary slice. Here the inner sink
-- has left bit true; its right output is !y, whereas at left=false the right output is y.
-- The inherited sink lifts to (true,true).
private abbrev OneBit := Fin 1
private def coupled (x : OneBit ⊕ OneBit → Bool) : OneBit ⊕ OneBit → Bool
  | .inl i => !(x (.inl i))
  | .inr i => xor (x (.inr i)) (x (.inl i))
private lemma coupled_ok : USO coupled := (check_spec _).mp (by decide +kernel)
example : representative coupled_ok (fun _ => true) = (fun _ => true) ∧
    inherited coupled_ok (fun _ => true) 0 = false := by decide +kernel

-- Empty-dimensional boundary: its unique pattern is witnessed by its sole vertex.
example : check (fun x : Fin 0 → Bool => x) = true ∧
    (fiber (fun x : Fin 0 → Bool => x) ∅ (fun _ => false) (fun _ => true)).card = 1 := by
  decide +kernel

-- On the failing face the two endpoints agree on the restricted pattern {2}.
-- Reversing direction 2 makes both sinks; the same operation on the spinner preserves USO.
example : (fiber (reverseDirs trap {2}) {0, 2} (vertex 1) (vertex 0)).card = 2 ∧
    (fiber (reverseDirs spinner {2}) {0, 2} (vertex 1) (vertex 0)).card = 1 := by decide +kernel
