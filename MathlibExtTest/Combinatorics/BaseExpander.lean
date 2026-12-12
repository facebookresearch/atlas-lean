/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BaseExpander

import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

open MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap

namespace MathlibExtTest.Combinatorics.BaseExpander

/-- Over the two-element field the affine-plane graph is a `(4, 2, √(1/2))`-graph. -/
example : (affinePlane (ZMod 2)).IsNDLambdaGraph (Real.sqrt (1 / 2)) := by
  have h := isNDLambdaGraph_affinePlane (K := ZMod 2)
  rwa [ZMod.card, Nat.cast_ofNat] at h

/-- Renaming the vertices of the affine plane over `ZMod 3` by swapping coordinates: the vertex
`(1, 2)` is `(2, 1)` of the affine plane, whose edge with label `2` leads to `(2, 2 · 2 - 1) =
(2, 0)`, renamed `(0, 2)`, arriving with label `2`. -/
example : ((affinePlane (ZMod 3)).equivVertices (Equiv.prodComm _ _)).rot ((1, 2), 2) =
    ((0, 2), 2) := by
  decide

/-- Renaming the vertices keeps the spectral bound. -/
example : ((affinePlane (ZMod 2)).equivVertices (Equiv.prodComm _ _)).IsNDLambdaGraph
    (Real.sqrt (1 / Fintype.card (ZMod 2))) :=
  isNDLambdaGraph_affinePlane.equivVertices _

/-- The smallest instance: from `F = ZMod 2` and a field `E` with four elements, the base
expander has `2⁸ = 256` vertices, degree `4`, and the (here trivial) bound `3/2 + 2 √(1/2)`. -/
example [Fintype (GaloisField 2 2)] [DecidableEq (GaloisField 2 2)]
    (e : GaloisField 2 2 ≃ ZMod 2 × ZMod 2) :
    Fintype.card (((GaloisField 2 2 × GaloisField 2 2) × (ZMod 2 × ZMod 2)) × (ZMod 2 × ZMod 2))
      = 256 ∧ (baseExpander e).IsNDLambdaGraph (3 / 2 + 2 * Real.sqrt (1 / 2)) := by
  have hE : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card]
  have h := isNDLambdaGraph_baseExpander e
  rw [ZMod.card, Nat.cast_ofNat] at h
  refine ⟨?_, h⟩
  simp [Fintype.card_prod, hE]

/-- A field with at least `2048` elements gives a `(q⁸, q², 1/16)`-graph; for example
`GaloisField 3 7`, with `3⁷ = 2187` elements, paired with a field of `3¹⁴` elements. -/
example [Fintype (GaloisField 3 7)] [DecidableEq (GaloisField 3 7)] [Fintype (GaloisField 3 14)]
    [DecidableEq (GaloisField 3 14)] (e : GaloisField 3 14 ≃ GaloisField 3 7 × GaloisField 3 7) :
    (baseExpander e).IsNDLambdaGraph (1 / 16) := by
  refine isNDLambdaGraph_baseExpander_of_le_card ?_ e
  rw [← Nat.card_eq_fintype_card, GaloisField.card 3 7 (by norm_num)]
  norm_num

end MathlibExtTest.Combinatorics.BaseExpander
