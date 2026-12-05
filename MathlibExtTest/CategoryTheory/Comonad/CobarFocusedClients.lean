/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Comonad.CobarCosimplicial
public import MathlibExtTest.CategoryTheory.Comonad.CobarClients

/-!
# The bundled two-sided cobar on distinct labelled coactions

The product comonad fixture has right coaction label 100 and left coaction label 7. Evaluate
its actual cosimplicial object through the simplex-category maps, rather than only the raw
operators. The explicit coordinate values fix the indexing convention: degree-zero endpoints,
both middle degree-two insertions and both codegeneracies have different values. The
noncommuting composites and the nonidentity section composite are further inequality checks,
and the final example is a coface–coface identity from Mathlib's cosimplicial API.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Comonad
open MathlibExtTest.CategoryTheory.Comonad.CobarClients

namespace MathlibExtTest.CategoryTheory.Comonad.CobarFocusedClients

/-- The actual bundled cosimplicial object of the labelled fixture. -/
abbrev B : CosimplicialObject (Type ⥤ Type) := twoSidedCobar G R L

/-- The degree-n object evaluated at Bool. -/
abbrev Y (n : ℕ) : Type := (B.obj (SimplexCategory.mk n)).obj Bool

/-- A coface of the actual bundled object, evaluated at Bool. -/
noncomputable abbrev δ (n : ℕ) (i : Fin (n + 2)) : Y n ⟶ Y (n + 1) :=
  (B.map (SimplexCategory.δ i)).app Bool

/-- A codegeneracy of the actual bundled object, evaluated at Bool. -/
noncomputable abbrev σ (n : ℕ) (i : Fin (n + 1)) : Y (n + 1) ⟶ Y n :=
  (B.map (SimplexCategory.σ i)).app Bool

example : Y 0 = Bool := by simp only [Y, B, twoSidedCobar_obj_obj] <;> rfl
example : Y 1 = (ℕ × Bool) := by simp only [Y, B, twoSidedCobar_obj_obj] <;> rfl
example : Y 2 = (ℕ × (ℕ × Bool)) := by simp only [Y, B, twoSidedCobar_obj_obj] <;> rfl

example : δ 0 0 true = (100, true) := by simp only [δ, B, twoSidedCobar_map_δ_app] <;> rfl
example : δ 0 1 true = (7, true) := by simp only [δ, B, twoSidedCobar_map_δ_app] <;> rfl
example : σ 0 0 (5, true) = true := by simp only [σ, B, twoSidedCobar_map_σ_app] <;> rfl

example : δ 1 0 (5, true) = (100, 5, true) := by simp only [δ, B, twoSidedCobar_map_δ_app] <;> rfl
example : δ 1 1 (5, true) = (5, 5, true) := by simp only [δ, B, twoSidedCobar_map_δ_app] <;> rfl
example : δ 1 2 (5, true) = (5, 7, true) := by simp only [δ, B, twoSidedCobar_map_δ_app] <;> rfl

example : δ 2 0 (5, 6, true) = (100, 5, 6, true) := by
  simp only [δ, B, twoSidedCobar_map_δ_app] <;> rfl
example : δ 2 1 (5, 6, true) = (5, 5, 6, true) := by
  simp only [δ, B, twoSidedCobar_map_δ_app] <;> rfl
example : δ 2 2 (5, 6, true) = (5, 6, 6, true) := by
  simp only [δ, B, twoSidedCobar_map_δ_app] <;> rfl
example : δ 2 3 (5, 6, true) = (5, 6, 7, true) := by
  simp only [δ, B, twoSidedCobar_map_δ_app] <;> rfl
example : σ 1 0 (5, 6, true) = (6, true) := by simp only [σ, B, twoSidedCobar_map_σ_app] <;> rfl
example : σ 1 1 (5, 6, true) = (5, true) := by simp only [σ, B, twoSidedCobar_map_σ_app] <;> rfl

example : δ 0 0 true ≠ δ 0 1 true := by
  simp only [δ, B, twoSidedCobar_map_δ_app]
  change ((100, true) : ℕ × Bool) ≠ (7, true)
  decide

example : (δ 0 0 ≫ δ 1 1) true ≠ (δ 0 1 ≫ δ 1 0) true := by
  simp only [δ, B, twoSidedCobar_map_δ_app]
  change ((100, 100, true) : ℕ × (ℕ × Bool)) ≠ (100, 7, true)
  decide

example : (σ 0 0 ≫ δ 0 0) (5, true) ≠ (5, true) := by
  simp only [σ, δ, B, twoSidedCobar_map_σ_app, twoSidedCobar_map_δ_app]
  change ((100, true) : ℕ × Bool) ≠ (5, true)
  decide

example : δ 0 0 ≫ δ 1 2 = δ 0 1 ≫ δ 1 0 :=
  congr_app (CosimplicialObject.δ_comp_δ B
    (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)) Bool

end MathlibExtTest.CategoryTheory.Comonad.CobarFocusedClients
