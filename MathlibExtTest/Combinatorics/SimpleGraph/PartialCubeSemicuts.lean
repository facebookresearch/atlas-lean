/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.Combinatorics.SimpleGraph.PartialCubeSemicuts

open SimpleGraph SimpleGraph.Semicube

-- The six-cycle occupies six of the eight vertices in its minimum cube, not a full cube.
private def ringDist (x y : Fin 6) : ℕ := let k := (x.val - y.val) + (y.val - x.val); min k (6 - k)
private abbrev hexagon : SimpleGraph (Fin 6) := fromRel fun x y => ringDist x y = 1
private instance : DecidableRel hexagon.Adj := inferInstanceAs
  (DecidableRel fun x y : Fin 6 => x ≠ y ∧ (ringDist x y = 1 ∨ ringDist y x = 1))
private theorem hexOK : check hexagon 0 ringDist = true := by decide +kernel
example : hexagon.IsPartialCube := ((check_spec _ _ _).mp hexOK).2.2
example : masks hexagon 0 ringDist = {{1, 2, 3}, {2, 3, 4}, {3, 4, 5}} := by decide +kernel
example : IsLeast {n : ℕ | ∃ f : Fin 6 ↪ (Fin n → Bool),
    ∀ x y, hammingDist (f x) (f y) = hexagon.dist x y} 3 := by
  have m := (extract hexagon hexOK).2
  rwa [show (masks hexagon 0 ringDist).card = 3 by decide +kernel] at m
example : hammingDist (fun s : ↥(masks hexagon 0 ringDist) => decide (2 ∈ s.val))
    (fun s : ↥(masks hexagon 0 ringDist) => decide (5 ∈ s.val)) = 3 := by
  exact ((extract _ hexOK).1 2 5).trans (by decide)

-- K_{2,3} passes the distance certificate and is bipartite, but fails convexity: the
-- semicube at 0 of the edge 0--2 contains 3 and 4, yet their geodesic via 1 leaves it.
private abbrev leftPart (x : Fin 5) := x.val < 2
private def cross (x y : Fin 5) : Prop := ¬(leftPart x ↔ leftPart y)
private instance : DecidableRel cross := fun _ _ => inferInstanceAs (Decidable (¬(_ ↔ _)))
private abbrev biclique : SimpleGraph (Fin 5) := fromRel cross
private instance : DecidableRel biclique.Adj := inferInstanceAs
  (DecidableRel fun x y : Fin 5 => x ≠ y ∧ (cross x y ∨ cross y x))
private def bDist (x y : Fin 5) : ℕ := if x = y then 0 else if cross x y then 1 else 2
private lemma bTable : Table biclique bDist := by unfold Table; decide +kernel
example : biclique.IsBipartite := ⟨fun x => if leftPart x then 0 else 1, by
  intro a b ab; change a ≠ b ∧ (cross a b ∨ cross b a) at ab; unfold cross at ab
  split_ifs <;> first | decide | tauto⟩
example : ¬biclique.IsPartialCube := by
  obtain ⟨conn, eq⟩ := (table_spec _ _).mp bTable
  intro pc; have yes := (check_spec biclique 0 bDist).mpr ⟨conn, eq, pc⟩
  exact (by decide +kernel : check biclique 0 bDist ≠ true) yes
example : 3 ∈ side biclique 0 2 ∧ 4 ∈ side biclique 0 2 ∧ 1 ∉ side biclique 0 2 ∧
    biclique.dist 3 1 + biclique.dist 1 4 = biclique.dist 3 4 := by
  have eq := ((table_spec _ _).mp bTable).2; simp only [side, Set.mem_ofPred_eq, ← eq]; decide

-- A single vertex needs no axis. A spurious all-zero distance table is rejected even for
-- a graph that genuinely embeds. A triangle fails despite having an exact distance table.
example : check (⊥ : SimpleGraph (Fin 1)) 0 (fun _ _ => 0) = true ∧
    (masks (⊥ : SimpleGraph (Fin 1)) 0 (fun _ _ => 0)).card = 0 := by decide +kernel
example : check hexagon 0 (fun _ _ => 0) = false := by decide +kernel
example : check (⊤ : SimpleGraph (Fin 3)) 0 (fun x y => if x = y then 0 else 1) = false := by
  decide +kernel

-- The induced five-vertex path 000, 100, 110, 111, 011 in a three-cube is not isometric
-- there: the endpoints differ in two bits but have path distance four (Ovchinnikov, Ex. 2.1).
private def lineDist (x y : Fin 5) := (x.val - y.val) + (y.val - x.val)
private abbrev line : SimpleGraph (Fin 5) := fromRel fun x y => lineDist x y = 1
private instance : DecidableRel line.Adj := inferInstanceAs
  (DecidableRel fun x y : Fin 5 => x ≠ y ∧ (lineDist x y = 1 ∨ lineDist y x = 1))
private def bent (x : Fin 5) (i : Fin 3) : Bool :=
  if i = 0 then decide (0 < x.val ∧ x.val < 4) else decide (i.val < x.val)
example : (∀ x y, line.Adj x y ↔ hammingDist (bent x) (bent y) = 1) ∧
    lineDist 0 4 = 4 ∧ hammingDist (bent 0) (bent 4) = 2 ∧
    check line 0 lineDist = true ∧ (masks line 0 lineDist).card = 4 := by decide +kernel

-- The natural-valued distance is zero across components. A singleton in the edgeless
-- two-vertex graph is therefore not closed under the distance equality used by `Convex`.
example : ¬ Convex (⊥ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2)) := by
  intro h
  have hmem : (0 : Fin 2) ∈ ({0} : Set (Fin 2)) := rfl
  have bad := h (z := (1 : Fin 2)) hmem hmem (by simp [SimpleGraph.dist_bot])
  simp at bad
