/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Coalgebra.Primitive
public import Mathlib.RingTheory.Coalgebra.GroupLike
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Abel

/-!
# The skew-primitive difference of group-like elements

The difference of two group-like elements satisfies the existing native
skew-primitive predicate. Its span therefore lies in the native
skew-primitive submodule. These statements use the retained native
coalgebra and submodule constructions.
-/

@[expose] public section

open TensorProduct

namespace Coalgebra

variable {R A B F : Type*} [CommSemiring R]
  [AddCommGroup A] [Module R A] [Coalgebra R A] {g h : A}

/-- The difference of two group-like elements is `(g,h)`-skew-primitive. -/
lemma IsGroupLikeElem.sub_isSkewPrimitiveElem
    (hg : IsGroupLikeElem R g) (hh : IsGroupLikeElem R h) :
    IsSkewPrimitiveElem R g h (g - h) where
  counit_eq_zero := by simp [map_sub, hg.counit_eq_one, hh.counit_eq_one]
  comul_eq_tmul_add_tmul := by
    rw [map_sub, hg.comul_eq_tmul_self, hh.comul_eq_tmul_self, tmul_sub, sub_tmul]
    abel

/-- The native skew-primitive submodule contains the span of the point difference. -/
lemma span_sub_le_skewPrimitive (hg : IsGroupLikeElem R g) (hh : IsGroupLikeElem R h) :
    Submodule.span R {g - h} ≤ skewPrimitive R g h := by
  apply Submodule.span_le.mpr
  intro a ha
  rw [Set.mem_singleton_iff] at ha
  subst a
  exact hg.sub_isSkewPrimitiveElem hh

/-- Native coalgebra homomorphisms carry this actual difference to the
skew-primitive difference of the actual image group-like elements. -/
lemma IsGroupLikeElem.map_sub_isSkewPrimitiveElem
    [AddCommGroup B] [Module R B] [Coalgebra R B]
    [FunLike F A B] [CoalgHomClass F R A B]
    (f : F) (hg : IsGroupLikeElem R g) (hh : IsGroupLikeElem R h) :
    IsSkewPrimitiveElem R (f g) (f h) (f g - f h) := by
  simpa only [map_sub] using (hg.sub_isSkewPrimitiveElem hh).map f

end Coalgebra
