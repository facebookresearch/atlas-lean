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

/-- For `X = Spec k` and its unique point `e`, the theorem applies, the inverse image of the
component `Set.univ` of `X` is the component `Set.univ` of `X_K`, and `Set.univ`, with its reduced
induced closed subscheme structure, is geometrically irreducible over `k`. -/
example {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    [Algebra.IsAlgebraic k K] (e : Spec (CommRingCat.of k)) :
    pullback.fst (𝟙 (Spec (CommRingCat.of k))) (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⁻¹'
        Set.univ = Set.univ ∧
      GeometricallyIrreducible ((Scheme.IdealSheafData.vanishingIdeal
        ⟨Set.univ, isClosed_univ⟩).subschemeι ≫ 𝟙 (Spec (CommRingCat.of k))) := by
  set gK := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have : IrreducibleSpace ↥(pullback (𝟙 (Spec (CommRingCat.of k))) gK) :=
    (pullback.snd (𝟙 _) gK).homeomorph.irreducibleSpace_iff.2 inferInstance
  have hX : Set.univ ∈ irreducibleComponents ↥(Spec (CommRingCat.of k)) := by
    rw [irreducibleComponents_eq_singleton]
    rfl
  have hK : Set.univ ∈ irreducibleComponents ↥(pullback (𝟙 (Spec (CommRingCat.of k))) gK) := by
    rw [irreducibleComponents_eq_singleton]
    rfl
  obtain ⟨x⟩ := (inferInstance : Nonempty ↥(pullback (𝟙 (Spec (CommRingCat.of k))) gK))
  have hx : pullback.fst (𝟙 _) gK x = e := Subsingleton.elim _ _
  have h : ∃! W : Set ↥(pullback (𝟙 (Spec (CommRingCat.of k))) gK),
      W ∈ irreducibleComponents _ ∧ ∃ x ∈ W, pullback.fst (𝟙 _) gK x = e := by
    refine ⟨Set.univ, ⟨hK, x, Set.mem_univ _, hx⟩, fun W ⟨hW, _⟩ => ?_⟩
    rw [irreducibleComponents_eq_singleton] at hW
    exact hW
  have H := (existsUnique_mem_irreducibleComponents_of_isAlgClosed_pullback (𝟙 _) e h).2
    Set.univ hX (Set.mem_univ e)
  exact ⟨H.1 Set.univ hK ⟨x, Set.mem_univ _, hx⟩, H.2⟩

end MathlibExtTest.AlgebraicGeometry.IrreducibleComponentAlgebraicClosure
