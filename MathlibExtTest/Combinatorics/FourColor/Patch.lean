/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FourColor.Cube
import MathlibExt.Combinatorics.FourColor.Jordan
import MathlibExt.Combinatorics.FourColor.Sew

/-! # Patches, sewing and the cubic map -/

namespace MetaMathlibExt.FourColor

open Hypermap

/-- The three-dart map on `ZMod 3` whose edge, node and face functions are all `x ↦ x + 1`. -/
private abbrev threeCycle : Hypermap where
  Dart := ZMod 3
  edge x := x + 1
  node x := x + 1
  face x := x + 1
  node_face_edge := by decide

/-- `[0, 1, 2]` is a Moebius path of `threeCycle`. -/
private lemma threeCycle_moebiusPath : threeCycle.MoebiusPath [0, 1, 2] := by
  refine ⟨by decide, ?_, ?_⟩
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, clink]
    decide
  · simp only [List.getLast_cons_cons, List.getLast_singleton]
    rw [nodePerm_symm_apply]
    exact ⟨[], [2], by decide, by decide⟩

/-- `threeCycle` is not planar. -/
private lemma not_planar_threeCycle : ¬ threeCycle.Planar :=
  fun h => planar_Jordan _ h _ threeCycle_moebiusPath

/-! ### Patching a component with its complement -/

-- `threeCycle` is the patch of the component of `0` and its complement along empty borders, so
-- its genus is the sum of the genera of the two pieces.
example : threeCycle.genus = (threeCycle.gcompDisk 0).genus + (threeCycle.gcompRem 0).genus :=
  genus_patch (patch_gcomp threeCycle 0)

-- The two pieces together have the three darts of `threeCycle`.
example : Nat.card (threeCycle.gcompDisk 0).Dart + Nat.card (threeCycle.gcompRem 0).Dart = 3 := by
  have h := card_patch (patch_gcomp threeCycle 0)
  simp only [Fintype.card_eq_nat_card, List.length_nil, zero_add] at h
  rw [h, Nat.card_eq_fintype_card]
  decide

-- Since `threeCycle` is not planar, its two pieces are not both planar.
example : ¬ ((threeCycle.gcompDisk 0).Planar ∧ (threeCycle.gcompRem 0).Planar) :=
  fun h => not_planar_threeCycle ((planar_patch (patch_gcomp threeCycle 0)).2 h)

-- The two pieces of a planar map are planar.
example : ((trivialOn Unit).gcompDisk ()).Planar ∧ ((trivialOn Unit).gcompRem ()).Planar :=
  (planar_patch (patch_gcomp (trivialOn Unit) ())).1 (planar_trivialOn Unit)

/-! ### Sewing along empty borders -/

/-- `threeCycle` sewn to the one-dart trivial map along empty borders, their disjoint union. -/
private abbrev sewnMap : Hypermap :=
  sewMap (Gd := threeCycle) (Gr := trivialOn Unit) (bGd := []) (bGr := [])
    ⟨trivial, List.Pairwise.nil⟩ ⟨trivial, List.nodup_nil⟩ rfl

-- The sewn functions act on each piece separately.
example : sewnMap.edge (Sum.inl 0) = Sum.inl 1 := by decide
example : sewnMap.face (Sum.inr ⟨(), by simp⟩) = Sum.inr ⟨(), by simp⟩ := by decide

-- The sewn map is a patch of its pieces, so its darts are those of the pieces ...
example : Fintype.card sewnMap.Dart = 4 := by
  have h := card_patch (sew_map_patch (Gd := threeCycle) (Gr := trivialOn Unit) (bGd := [])
    (bGr := []) ⟨trivial, List.Pairwise.nil⟩ ⟨trivial, List.nodup_nil⟩ rfl)
  change _ = 0 + Fintype.card sewnMap.Dart at h
  rw [zero_add] at h
  rw [← h]
  decide

-- ... its genus is the sum of their genera ...
example : sewnMap.genus = threeCycle.genus + (trivialOn Unit).genus :=
  genus_patch (sew_map_patch _ _ _)

-- ... and it is not planar, since `threeCycle` is not.
example : ¬ sewnMap.Planar :=
  fun h => not_planar_threeCycle ((planar_patch (sew_map_patch _ _ _)).1 h).1

/-! ### The cubic map -/

-- `threeCycle.cube` has six darts for each dart of `threeCycle`.
example : Nat.card threeCycle.cube.Dart = 18 := by
  rw [card_cube, Nat.card_eq_fintype_card]
  decide

-- It has one edge for each pair of darts and one node for each triple.
example : numOrbits threeCycle.cube.edgePerm = 9 := by
  rw [numOrbits_cube_edge, Nat.card_eq_fintype_card]
  decide
example : numOrbits threeCycle.cube.nodePerm = 6 := by
  rw [numOrbits_cube_node, Nat.card_eq_fintype_card]
  decide

-- Its edge and node functions, computed on darts.
example : threeCycle.cube.edge (CubeTag.en, (0 : ZMod 3)) = (CubeTag.nf, 1) := by decide
example : threeCycle.cube.node (CubeTag.fe, (0 : ZMod 3)) = (CubeTag.n, 2) := by decide
example : ∀ u : threeCycle.cube.Dart, threeCycle.cube.edge u ≠ u := by decide

-- It is plain and cubic, and it has the genus of `threeCycle`, so it is not planar.
example : threeCycle.cube.Plain ∧ threeCycle.cube.Cubic := ⟨plain_cube _, cubic_cube _⟩
example : threeCycle.cube.genus = threeCycle.genus := genus_cube _
example : ¬ threeCycle.cube.Planar := fun h => not_planar_threeCycle ((planar_cube _).1 h)
example : (trivialOn Unit).cube.Planar := (planar_cube _).2 (planar_trivialOn Unit)

end MetaMathlibExt.FourColor
