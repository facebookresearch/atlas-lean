/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.GeneralArcHypercoverModels

/-! Coordinate checks for faces, degeneracies and their composite in the relative Čech nerve. -/

open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.AlgebraicGeometry.GeneralArcCoverModels
open MathlibExt.AlgebraicGeometry.GeneralArcHypercoverModels
open scoped Simplicial

noncomputable section

variable {X Y : QcqsScheme} (f : Y ⟶ X) [HasFiniteProducts (Over X)]

private abbrev nerve := (native_qcqs_cech f).simplicial

private abbrev proj (n : ℕ) (i : Fin (n + 1)) := Pi.π (cechProduct f n) i

private theorem map_proj {n m : SimplexCategoryᵒᵖ} (a : n ⟶ m) (i : Fin (m.unop.len + 1)) :
    (nerve f).map a ≫ proj f m.unop.len i = proj f n.unop.len (a.unop.toOrderHom i) := by
  exact Pi.lift_comp_π (f := cechProduct f m.unop.len)
    (fun j => proj f n.unop.len (a.unop.toOrderHom j)) i

-- In degree zero the comparison is the identity on the original singleton product.
example : ((native_qcqs_cech f).comparison (op ⦋0⦌)).hom = 𝟙 (piObj (cechProduct f 0)) := rfl

-- The two faces of an edge pick the opposite endpoints.
example : (nerve f).δ (0 : Fin 2) ≫ proj f 0 0 = proj f 1 1 ∧
    (nerve f).δ (1 : Fin 2) ≫ proj f 0 0 = proj f 1 0 :=
  ⟨map_proj f (SimplexCategory.δ (0 : Fin 2)).op 0,
   map_proj f (SimplexCategory.δ (1 : Fin 2)).op 0⟩

-- The middle face takes vertices 0 and 2 of a 2-simplex, not 0 and 1.
example : (nerve f).δ (1 : Fin 3) ≫ proj f 1 0 = proj f 2 0 ∧
    (nerve f).δ (1 : Fin 3) ≫ proj f 1 1 = proj f 2 2 :=
  ⟨map_proj f (SimplexCategory.δ (1 : Fin 3)).op 0,
   map_proj f (SimplexCategory.δ (1 : Fin 3)).op 1⟩

-- The last degeneracy takes (x₀, x₁) to (x₀, x₁, x₁).
example : (nerve f).σ (1 : Fin 2) ≫ proj f 2 0 = proj f 1 0 ∧
    (nerve f).σ (1 : Fin 2) ≫ proj f 2 1 = proj f 1 1 ∧
    (nerve f).σ (1 : Fin 2) ≫ proj f 2 2 = proj f 1 1 :=
  ⟨map_proj f (SimplexCategory.σ (1 : Fin 2)).op 0,
   map_proj f (SimplexCategory.σ (1 : Fin 2)).op 1,
   map_proj f (SimplexCategory.σ (1 : Fin 2)).op 2⟩

-- Delete the middle vertex, then repeat the first: the middle output is now vertex 0.
example : ((nerve f).δ (1 : Fin 3) ≫ (nerve f).σ (0 : Fin 2)) ≫ proj f 2 1 = proj f 2 0 := by
  change ((nerve f).map _ ≫ (nerve f).map _) ≫ _ = _
  rw [← Functor.map_comp]
  exact map_proj f _ 1
