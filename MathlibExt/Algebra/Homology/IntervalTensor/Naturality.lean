/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.IntervalTensor.Correspondence
import Mathlib.Tactic

/-!
# Changing source and target in the interval correspondence
-/

public noncomputable section
open CategoryTheory HomologicalComplex
namespace ChainComplex.IntervalTensor
universe u
variable {R : Type u} [CommRing R] {B C D E : ChainComplex (ModuleCat.{u} R) ℕ}

lemma vertex_map (a : B ⟶ C) (v n) :
    vertex B v n ≫ (tensorHom (𝟙 (interval R)) a).f n = a.f n ≫ vertex C v n := by
  rw [vertex, Category.assoc, ι_mapBifunctorMap]; rfl

lemma edge_map (a : B ⟶ C) (n) :
    edge B n ≫ (tensorHom (𝟙 (interval R)) a).f (n + 1) = a.f n ≫ edge C n := by
  rw [edge, Category.assoc, ι_mapBifunctorMap]; rfl

/-- **The interval-tensor correspondence is natural in both chain complexes.**
Precomposing both endpoints and their homotopy by $a:B\to C$, and postcomposing them by
$b:D\to E$, gives the chain map obtained from the original one by precomposition with
$1_I\otimes a$ and postcomposition with $b$. The statement concerns actual chain maps, not
classes in the homotopy category.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 2, printed p. 280, for the chain-map correspondence. Its naturality for
nonnegative complexes over a commutative ring is derived here. -/
lemma assemble_natural {f₀ f₁ : C ⟶ D} (h : Homotopy f₁ f₀) (a : B ⟶ C) (b : D ⟶ E) :
    assemble ((h.compLeft a).compRight b) = tensorHom (𝟙 (interval R)) a ≫ assemble h ≫ b := by
  apply HomologicalComplex.hom_ext; intro n
  apply degree_ext B
  · intro v; simp only [comp_f, vertex_assemble]
    rw [← Category.assoc, vertex_map, Category.assoc (a.f n) (vertex C v n),
      ← Category.assoc (vertex C v n), vertex_assemble]
    cases v <;> simp
  · intro j hj; cases hj; simp only [eqToHom_refl, Category.id_comp, comp_f, edge_assemble]
    rw [← Category.assoc, edge_map, Category.assoc (a.f j),
      ← Category.assoc (edge C j), edge_assemble]
    exact Category.assoc _ _ _

end ChainComplex.IntervalTensor
