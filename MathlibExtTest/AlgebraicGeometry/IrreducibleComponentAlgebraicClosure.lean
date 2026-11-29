/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IrreducibleComponentAlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Tests for the irreducible component through a point from the algebraic closure
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.IrreducibleComponentAlgebraicClosure

open _root_.AlgebraicGeometry CategoryTheory Limits

/-- Uniqueness of the component of `X_K` meeting the fibre over `e` gives uniqueness downstairs. -/
example {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k)) (e : X)
    (h : ∃! W : Set ↥(pullback f
        (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))),
      W ∈ irreducibleComponents _ ∧ ∃ x ∈ W, pullback.fst f
        (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))) x = e) :
    ∃! Z : Set X, Z ∈ irreducibleComponents X ∧ e ∈ Z :=
  (existsUnique_mem_irreducibleComponents_of_isAlgClosed_pullback f e h).1

end MathlibExtTest.AlgebraicGeometry.IrreducibleComponentAlgebraicClosure
