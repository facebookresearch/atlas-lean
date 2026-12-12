/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.StableMarkedCurve

/-!
# Tests for prestable and stable marked curves

A scheme smooth over a field has no nodes, and the stability inequality `2 g_v - 2 + n_v > 0`
holds for a rational component with three special points and for an elliptic component with one,
but fails with fewer.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.StableMarkedCurve

namespace MathlibExtTest.AlgebraicGeometry.StableMarkedCurve

universe u

/-- Every point of a scheme smooth over a field is smooth. -/
example {k : Type u} [Field k] (C : Over (Spec (.of k))) [Smooth C.hom] (x : C.left) :
    IsSmoothPoint C x :=
  ⟨⊤, trivial, inferInstance⟩

/-- A scheme smooth over a field has no nodes. -/
example {k : Type u} [Field k] (C : Over (Spec (.of k))) [Smooth C.hom] : nodes C = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx => hx.2 ⟨⊤, trivial, inferInstance⟩

example : (0 : ℤ) < 2 * ((0 : ℕ) : ℤ) - 2 + ((3 : ℕ) : ℤ) := by norm_num

example : ¬ (0 : ℤ) < 2 * ((0 : ℕ) : ℤ) - 2 + ((2 : ℕ) : ℤ) := by norm_num

example : ¬ (0 : ℤ) < 2 * ((1 : ℕ) : ℤ) - 2 + ((0 : ℕ) : ℤ) := by norm_num

/-- The case split of `stability_inequality_iff` at genus `1`. -/
example (nv : ℕ) : 0 < 2 * ((1 : ℕ) : ℤ) - 2 + nv ↔ 1 ≤ nv := by
  rw [stability_inequality_iff]
  simp

/-- Components of genus at least `2` are always stable. -/
example (gv nv : ℕ) (h : 2 ≤ gv) : 0 < 2 * (gv : ℤ) - 2 + nv :=
  (stability_inequality_iff gv nv).2 ⟨fun h0 => by omega, fun h1 => by omega⟩

end MathlibExtTest.AlgebraicGeometry.StableMarkedCurve
