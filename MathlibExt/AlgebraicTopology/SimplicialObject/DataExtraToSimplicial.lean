/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.AlgebraicTopology.SimplicialObject.DataExtraDegeneracy
public import MathlibExt.AlgebraicTopology.SimplicialObject.DataRightExtraDegeneracy
public import MathlibExt.AlgebraicTopology.SimplicialObject.AugmentedRightExtraDegeneracy
public import MathlibExt.AlgebraicTopology.SimplicialObject.ToAugmented
public import Mathlib.AlgebraicTopology.ExtraDegeneracy

/-!
Transport of left- and right-handed `Data`-level extra degeneracies to genuine
augmented simplicial objects, reusing the generic `Data`-to-simplicial
comparison without reproving simplicial identities.
-/

@[expose] public section

open CategoryTheory Opposite Simplicial

universe v u

namespace CategoryTheory
namespace SimplicialObject
namespace Data
namespace Augmented

variable {C : Type u} [Category.{v} C]

/--
Transport a left data-level extra degeneracy to Mathlib's augmented simplicial-object structure.
The underlying section `s'` and each extra degeneracy `s n` are the same morphisms.
-/
noncomputable def ExtraDegeneracy.toSimplicial {X : Augmented C}
    (ed : ExtraDegeneracy X) :
    SimplicialObject.Augmented.ExtraDegeneracy X.toSimplicialAugmented where
  s' := by
    have hR : X.toSimplicialAugmented.right = X.right := rfl
    have h0 : X.toSimplicialAugmented.left _⦋0⦌ = X.left.obj 0 := rfl
    exact hR ▸ h0 ▸ ed.s'
  s n := by
    have h0 : X.toSimplicialAugmented.left _⦋n⦌ = X.left.obj n := rfl
    have h1 : X.toSimplicialAugmented.left _⦋n + 1⦌ = X.left.obj (n + 1) := rfl
    exact h0 ▸ h1 ▸ ed.s n
  s'_comp_ε := by
    rw [toSimplicialAugmented_hom_app_mk]
    exact ed.s'_comp_ε
  s₀_comp_δ₁ := by
    simp only [SimplicialObject.δ_def, toSimplicialAugmented_left_map_δ,
      toSimplicialAugmented_hom_app_mk]
    exact ed.s₀_comp_δ₁
  s_comp_δ₀ := by
    intro n
    simp only [SimplicialObject.δ_def, toSimplicialAugmented_left_map_δ]
    exact ed.s_comp_δ₀ n
  s_comp_δ := by
    intro n i
    simp only [SimplicialObject.δ_def, toSimplicialAugmented_left_map_δ]
    exact ed.s_comp_δ n i
  s_comp_σ := by
    intro n i
    simp only [SimplicialObject.σ_def, toSimplicialAugmented_left_map_σ]
    exact ed.s_comp_σ n i

@[simp]
theorem ExtraDegeneracy.toSimplicial_s' {X : Augmented C} (ed : ExtraDegeneracy X) :
    ed.toSimplicial.s' = ed.s' :=
  rfl

@[simp]
theorem ExtraDegeneracy.toSimplicial_s {X : Augmented C} (ed : ExtraDegeneracy X) (n : ℕ) :
    ed.toSimplicial.s n = ed.s n :=
  rfl

/--
Transport a right data-level extra degeneracy to the augmented simplicial-object right structure.
The underlying section `s'` and each extra degeneracy `s n` are the same morphisms.
-/
noncomputable def RightExtraDegeneracy.toSimplicial {X : Augmented C}
    (ed : RightExtraDegeneracy X) :
    SimplicialObject.Augmented.RightExtraDegeneracy X.toSimplicialAugmented where
  s' := by
    have hR : X.toSimplicialAugmented.right = X.right := rfl
    have h0 : X.toSimplicialAugmented.left _⦋0⦌ = X.left.obj 0 := rfl
    exact hR ▸ h0 ▸ ed.s'
  s n := by
    have h0 : X.toSimplicialAugmented.left _⦋n⦌ = X.left.obj n := rfl
    have h1 : X.toSimplicialAugmented.left _⦋n + 1⦌ = X.left.obj (n + 1) := rfl
    exact h0 ▸ h1 ▸ ed.s n
  s'_comp_ε := by
    rw [toSimplicialAugmented_hom_app_mk]
    exact ed.s'_comp_ε
  s₀_comp_δ₀ := by
    simp only [SimplicialObject.δ_def, toSimplicialAugmented_left_map_δ,
      toSimplicialAugmented_hom_app_mk]
    exact ed.s₀_comp_δ₀
  s_comp_δ_last := by
    intro n
    simp only [SimplicialObject.δ_def, toSimplicialAugmented_left_map_δ]
    exact ed.s_comp_δ_last n
  s_comp_δ := by
    intro n i
    simp only [SimplicialObject.δ_def, toSimplicialAugmented_left_map_δ]
    exact ed.s_comp_δ n i
  s_comp_σ := by
    intro n i
    simp only [SimplicialObject.σ_def, toSimplicialAugmented_left_map_σ]
    exact ed.s_comp_σ n i

@[simp]
theorem RightExtraDegeneracy.toSimplicial_s' {X : Augmented C} (ed : RightExtraDegeneracy X) :
    ed.toSimplicial.s' = ed.s' :=
  rfl

@[simp]
theorem RightExtraDegeneracy.toSimplicial_s {X : Augmented C} (ed : RightExtraDegeneracy X)
    (n : ℕ) : ed.toSimplicial.s n = ed.s n :=
  rfl

end Augmented
end Data
end SimplicialObject
end CategoryTheory

end
