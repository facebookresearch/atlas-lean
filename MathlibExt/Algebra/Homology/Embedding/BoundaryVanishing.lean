/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Embedding.HomEquiv

/-!
# Actual differential vanishing at an embedding boundary

The native boundary predicates identify the unique incoming or outgoing
edge that crosses the image. Vanishing of those actual differentials is
equivalent to vanishing on every crossing edge. Incoming vanishing is
exactly the native `HasLift` condition for the restriction identity;
outgoing vanishing is its native opposite condition.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {I : Type w} {J : Type w'} {c : ComplexShape I} {d : ComplexShape J}
  (K : HomologicalComplex C d) (e : c.Embedding d) [e.IsRelIff]

/-- A missing source predecessor makes the restricted incoming differential
zero, regardless of the ambient differential crossing the image. -/
theorem restriction_d_prev_eq_zero_of_boundaryGE (j : I) (hj : e.BoundaryGE j) :
    (K.restriction e).d (c.prev j) j = 0 := by
  apply (K.restriction e).shape
  intro h
  exact (e.not_boundaryGE_next h) hj

/-- A missing source successor makes the restricted outgoing differential
zero; the corresponding ambient differential need not be zero. -/
theorem restriction_d_next_eq_zero_of_boundaryLE (j : I) (hj : e.BoundaryLE j) :
    (K.restriction e).d j (c.next j) = 0 := by
  apply (K.restriction e).shape
  intro h
  exact (e.not_boundaryLE_prev h) hj

/-- The native incoming boundary condition is precisely actual vanishing
on every differential from outside the image to an image degree. -/
theorem incomingBoundaryVanishing_iff_crossing :
    (∀ j, e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0) ↔
      ∀ j i', d.Rel i' (e.f j) → (∀ i, e.f i ≠ i') → K.d i' (e.f j) = 0 := by
  constructor
  · intro h j i' hij hi'
    have hb := e.boundaryGE hij hi'
    have hp := d.prev_eq' hij
    simpa only [hp] using h j hb
  · intro h j hb
    exact h j _ hb.1 (hb.notMem hb.1)

/-- The native outgoing boundary condition is precisely actual vanishing
on every differential from an image degree to outside the image. -/
theorem outgoingBoundaryVanishing_iff_crossing :
    (∀ j, e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0) ↔
      ∀ j k', d.Rel (e.f j) k' → (∀ k, e.f k ≠ k') → K.d (e.f j) k' = 0 := by
  constructor
  · intro h j k' hjk hk'
    have hb := e.boundaryLE hjk hk'
    have hn := d.next_eq' hjk
    simpa only [hn] using h j hb
  · intro h j hb
    exact h j _ hb.1 (hb.notMem hb.1)

section HasLift

variable [HasZeroObject C]

/-- Actual incoming boundary vanishing supplies exactly the existing
native lift of the restriction identity. -/
theorem incomingBoundaryVanishing_iff_hasLift :
    (∀ j, e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0) ↔
      e.HasLift (𝟙 (K.restriction e)) := by
  constructor
  · intro h j hb i' hij
    have hp := d.prev_eq' hij
    change K.d i' (e.f j) ≫ 𝟙 (K.X (e.f j)) = 0
    rw [Category.comp_id, ← hp]
    exact h j hb
  · intro h j hb
    simpa only [HomologicalComplex.id_f, Category.comp_id] using h j hb _ hb.1

/-- Outgoing vanishing is the incoming native lift condition on the
opposite complex and opposite embedding. No geometric closure is assumed. -/
theorem outgoingBoundaryVanishing_iff_hasLift_op :
    (∀ j, e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0) ↔
      e.op.HasLift (𝟙 (K.op.restriction e.op)) := by
  rw [← incomingBoundaryVanishing_iff_hasLift K.op e.op]
  constructor
  · intro h j hb
    have hd := h j ((ComplexShape.Embedding.op_boundaryGE_iff e).1 hb)
    change (K.d (e.f j) (d.next (e.f j))).op = 0
    simpa only [op_zero] using congrArg Quiver.Hom.op hd
  · intro h j hb
    have hd := h j ((ComplexShape.Embedding.op_boundaryGE_iff e).2 hb)
    change (K.d (e.f j) (d.next (e.f j))).op = 0 at hd
    exact Quiver.Hom.op_inj (by simpa only [← op_zero] using hd)

end HasLift

variable [e.IsTruncLE] in
/-- Incoming geometric closure implies actual vanishing by absence of
crossing edges; actual vanishing does not require that closure. -/
theorem incomingBoundaryVanishing_of_isTruncLE :
    ∀ j, e.BoundaryGE j → K.d (d.prev (e.f j)) (e.f j) = 0 := by
  intro j hj
  exact hj.false_of_isTruncLE.elim

variable [e.IsTruncGE] in
/-- Outgoing geometric closure implies actual vanishing by absence of
crossing edges. -/
theorem outgoingBoundaryVanishing_of_isTruncGE :
    ∀ j, e.BoundaryLE j → K.d (e.f j) (d.next (e.f j)) = 0 := by
  intro j hj
  exact hj.false_of_isTruncGE.elim

end HomologicalComplex
