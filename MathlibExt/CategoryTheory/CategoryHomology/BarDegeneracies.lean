/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.CategoryHomology.BarFaces

/-!
# Degeneracy identities for coefficient bars

Inserting repeated vertices twice satisfies the degeneracy-degeneracy
simplicial identity for the coefficient category bar. The endpoint-arrow
identity passes through the coefficient functor, and the coproduct
injections determine the resulting equality of bar maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits CategoryTheory.nerve

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.CategoryHomology

variable {C : Type u₁} [Category.{v₁} C]
  {A : Type u₂} [Category.{v₂} A]
  [HasCoproducts.{max u₁ v₁} A]
  (M : CategoryTheory.Functor C A)

omit [HasCoproducts.{max u₁ v₁} A] in
/-- For `i,j : Fin (n + 1)` with `i ≤ j` and an `n`-chain `F`,
the left-endpoint arrows for duplicating `j` then `i.castSucc`, transported along
`SSet.σ_comp_σ_apply hij F`, equal those for duplicating `i` then `j.succ`:
`(degeneracyLeftHom j F ≫ degeneracyLeftHom i.castSucc ((nerve C).σ j F)) ≫ eqToHom _ =
degeneracyLeftHom i F ≫ degeneracyLeftHom j.succ ((nerve C).σ i F)`.
The transport acts on the left objects of the resulting `(n + 2)`-chains. -/
theorem degeneracyLeftHom_degeneracyLeftHom {n : ℕ}
    (i j : Fin (n + 1)) (hij : i ≤ j) (F : ComposableArrows C n) :
    (degeneracyLeftHom j F ≫
        degeneracyLeftHom i.castSucc ((nerve C).σ j F)) ≫
      eqToHom (congrArg (fun K : ComposableArrows C (n + 2) ↦ K.left)
        (SSet.σ_comp_σ_apply (S := nerve C) hij F)) =
    degeneracyLeftHom i F ≫
      degeneracyLeftHom j.succ ((nerve C).σ i F) := by
  have hIndex : j.predAbove (i.castSucc.predAbove (0 : Fin (n + 3))) =
      i.predAbove (j.succ.predAbove (0 : Fin (n + 3))) := by
    exact SimplexCategory.congr_toOrderHom_apply
      (SimplexCategory.σ_comp_σ hij).symm (0 : Fin (n + 3))
  unfold degeneracyLeftHom mapLeftHom
  change (F.map _ ≫ F.map _) ≫ eqToHom _ = F.map _ ≫ F.map _
  rw [← F.map_comp]
  rw [← F.map_comp]
  change F.map _ ≫
      eqToHom (congrArg (fun K : ComposableArrows C (n + 2) ↦ K.left)
        (SSet.σ_comp_σ_apply (S := nerve C) hij F)) = F.map _
  conv_lhs =>
    rhs
    change eqToHom (congrArg F.obj hIndex)
    exact (eqToHom_map F hIndex).symm
  calc
    F.map _ ≫ F.map (eqToHom hIndex) =
        F.map (_ ≫ eqToHom hIndex) := (F.map_comp _ _).symm
    _ = F.map _ := congrArg F.map (Subsingleton.elim _ _)

omit [HasCoproducts.{max u₁ v₁} A] in
/-- For `i,j : Fin (n + 1)`, `i ≤ j` and an `n`-chain `F`,
the coefficient images of the transported degeneracy paths satisfy
`(coefficientDegeneracyHom M j F ≫ coefficientDegeneracyHom M i.castSucc ((nerve C).σ j F)) ≫
eqToHom _ = coefficientDegeneracyHom M i F ≫ coefficientDegeneracyHom M j.succ ((nerve C).σ i F)`.
The transport is induced by `SSet.σ_comp_σ_apply hij F` on `K ↦ M.obj K.left`. -/
theorem coefficientDegeneracyHom_degeneracyDegeneracy {n : ℕ}
    (i j : Fin (n + 1)) (hij : i ≤ j) (F : ComposableArrows C n) :
    (coefficientDegeneracyHom M j F ≫
        coefficientDegeneracyHom M i.castSucc ((nerve C).σ j F)) ≫
      eqToHom (congrArg (fun K : ComposableArrows C (n + 2) ↦ M.obj K.left)
        (SSet.σ_comp_σ_apply (S := nerve C) hij F)) =
    coefficientDegeneracyHom M i F ≫
      coefficientDegeneracyHom M j.succ ((nerve C).σ i F) := by
  have h := congrArg M.map (degeneracyLeftHom_degeneracyLeftHom i j hij F)
  simpa only [coefficientDegeneracyHom, Functor.map_comp, eqToHom_map,
    Category.assoc] using h

/-- For `i,j : Fin (n + 1)` with `i ≤ j`, the two degeneracy composites
from degree `n` to degree `n + 2` agree:
`coefficientBarDegeneracy M j ≫ coefficientBarDegeneracy M i.castSucc =
coefficientBarDegeneracy M i ≫ coefficientBarDegeneracy M j.succ`. -/
theorem coefficientBarDegeneracy_comp_degeneracy {n : ℕ}
    (i j : Fin (n + 1)) (hij : i ≤ j) :
    coefficientBarDegeneracy M j ≫ coefficientBarDegeneracy M i.castSucc =
      coefficientBarDegeneracy M i ≫ coefficientBarDegeneracy M j.succ := by
  simpa only [coefficientBarSimplicial_σ, coefficientBarSimplicial_obj] using
    (coefficientBarSimplicial M).σ_comp_σ hij

end CategoryTheory.CategoryHomology

end
