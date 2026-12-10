/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FourColor.Jordan

/-! # Planar and non-planar hypermaps -/

namespace MetaMathlibExt.FourColor

open Hypermap

-- A map whose three functions are the identity is planar.
example : (trivialOn Unit).Planar := planar_trivialOn Unit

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

-- So `threeCycle` is not planar (it has genus one).
example : ¬ threeCycle.Planar := fun h => planar_Jordan _ h _ threeCycle_moebiusPath

end MetaMathlibExt.FourColor
