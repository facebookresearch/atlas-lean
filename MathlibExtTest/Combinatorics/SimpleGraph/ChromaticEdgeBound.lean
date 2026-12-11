/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.ChromaticEdgeBound
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Tests for the chromatic edge bound -/

open SimpleGraph

-- The zero-edge bound does not require an inhabited vertex type.
example {V : Type*} [Finite V] (G : SimpleGraph V) (hm : G.edgeSet.ncard = 0) :
    G.chromaticNumber.toNat ≤ 1 := by
  have h := G.chromaticNumber_le_half_add_sqrt_ncard_edgeSet
  norm_num [hm] at h
  exact h

-- The edge-count bound is sharp for a triangle.
example : 3 ≤ (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard := by
  simpa using (⊤ : SimpleGraph (Fin 3)).choose_two_chromaticNumber_le_ncard_edgeSet

-- Three edges suffice for at most three colors, with no chosen enumeration of the vertices.
example {V : Type*} [Finite V] (G : SimpleGraph V) (hm : G.edgeSet.ncard = 3) :
    G.chromaticNumber.toNat ≤ 3 := by
  have h := G.chromaticNumber_le_half_add_sqrt_ncard_edgeSet
  norm_num [hm] at h
  exact h
