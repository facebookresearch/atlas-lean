/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.Opposite

/-!
# Original spectral-sequence support under interval reversal

The two missing-neighbor conditions of the recipe interchange when
the interval order and page shape are reversed. Negating degree sends the
`deg-1` and `deg+1` support objects to the corresponding opposite
objects, so no new endpoint-vanishing assumption is required.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe uC vC uI uK

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} [Preorder I] {K : Type uK}
  {c : ℤ → ComplexShape K} {r₀ : ℤ}

/-- The missing-neighbor support conditions give the two support
conditions of the reversed recipe for the opposite spectral object. -/
instance hasSpectralSequence_op (X : SpectralObject C I)
    (data : SpectralSequenceDataCore I c r₀) [X.HasSpectralSequence data] :
    X.op.HasSpectralSequence data.op where
  isZero_H_obj_mk₁_i₀_le r r' pq hpq n hn hrr' hr := by
    change n = -data.deg pq + 1 at hn
    have hn' : -n = data.deg pq - 1 := by omega
    have h := X.isZero_H_obj_mk₁_i₃_le data r r' hrr' hr pq hpq (-n) hn'
    change IsZero (Opposite.op ((X.H (-n)).obj (mk₁
      (((orderDualEquivalence I).functor.map
        (homOfLE (data.op.i₀_le r r' pq hrr' hr))).unop))))
    have ha : ((orderDualEquivalence I).functor.map
        (homOfLE (data.op.i₀_le r r' pq hrr' hr))).unop =
      homOfLE (data.i₃_le r r' pq hrr' hr) := Subsingleton.elim _ _
    simpa only [ha] using h.op
  isZero_H_obj_mk₁_i₃_le r r' pq hpq n hn hrr' hr := by
    change n = -data.deg pq - 1 at hn
    have hn' : -n = data.deg pq + 1 := by omega
    have h := X.isZero_H_obj_mk₁_i₀_le data r r' hrr' hr pq hpq (-n) hn'
    change IsZero (Opposite.op ((X.H (-n)).obj (mk₁
      (((orderDualEquivalence I).functor.map
        (homOfLE (data.op.i₃_le r r' pq hrr' hr))).unop))))
    have ha : ((orderDualEquivalence I).functor.map
        (homOfLE (data.op.i₃_le r r' pq hrr' hr))).unop =
      homOfLE (data.i₀_le r r' pq hrr' hr) := Subsingleton.elim _ _
    simpa only [ha] using h.op

/-- Unop support is the same reversed support carried by the exact
double-opposite coefficient equivalence, with no new vanishing assumption. -/
instance hasSpectralSequence_unop (X : SpectralObject Cᵒᵖ I)
    (data : SpectralSequenceDataCore I c r₀) [X.HasSpectralSequence data] :
    X.unop.HasSpectralSequence data.op := by
  letI : (unopUnop C).Additive :=
    { map_add := by
        intro A B f g
        change (f + g).unop.unop = f.unop.unop + g.unop.unop
        rw [unop_add, unop_add] }
  change ((unopUnop C).mapSpectralObject X.op).HasSpectralSequence data.op
  infer_instance

end CategoryTheory.Abelian.SpectralObject
