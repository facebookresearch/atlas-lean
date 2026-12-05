/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.CategoryHomology.BarConstruction

/-!
# Face identities for coefficient bars

Successive deletion of vertices satisfies the face-face simplicial identity
for the coefficient category bar. The endpoint-arrow equality passes through
the coefficient functor; equality on coproduct summands gives the equality of
bar face maps.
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
/-- For `i,j : Fin (n + 2)` with `i ≤ j` and an `(n + 2)`-chain `F`,
the left-endpoint arrows for deleting `j.succ` then `i`, followed by transport along
`SSet.δ_comp_δ_apply hij F`, equal those for deleting `i.castSucc` then `j`:
`(faceLeftHom j.succ F ≫ faceLeftHom i ((nerve C).δ j.succ F)) ≫ eqToHom _ =
faceLeftHom i.castSucc F ≫ faceLeftHom j ((nerve C).δ i.castSucc F)`.
The transport is induced by the equality of the two resulting chains on their left objects. -/
theorem faceLeftHom_faceLeftHom {n : ℕ} (i j : Fin (n + 2))
    (hij : i ≤ j) (F : ComposableArrows C (n + 2)) :
    (faceLeftHom j.succ F ≫
        faceLeftHom i ((nerve C).δ j.succ F)) ≫
      eqToHom (congrArg (fun K : ComposableArrows C n ↦ K.left)
        (SSet.δ_comp_δ_apply (S := nerve C) hij F)) =
    faceLeftHom i.castSucc F ≫
      faceLeftHom j ((nerve C).δ i.castSucc F) := by
  have hIndex : j.succ.succAbove (i.succAbove (0 : Fin (n + 1))) =
      i.castSucc.succAbove (j.succAbove (0 : Fin (n + 1))) := by
    exact SimplexCategory.congr_toOrderHom_apply
      (SimplexCategory.δ_comp_δ hij) (0 : Fin (n + 1))
  unfold faceLeftHom mapLeftHom
  change (F.map _ ≫ F.map _) ≫ eqToHom _ = F.map _ ≫ F.map _
  rw [← F.map_comp]
  rw [← F.map_comp]
  change F.map _ ≫
      eqToHom (congrArg (fun K : ComposableArrows C n ↦ K.left)
        (SSet.δ_comp_δ_apply (S := nerve C) hij F)) = F.map _
  conv_lhs =>
    rhs
    change eqToHom (congrArg F.obj hIndex)
    exact (eqToHom_map F hIndex).symm
  calc
    F.map _ ≫ F.map (eqToHom hIndex) =
        F.map (_ ≫ eqToHom hIndex) := (F.map_comp _ _).symm
    _ = F.map _ := congrArg F.map (Subsingleton.elim _ _)

omit [HasCoproducts.{max u₁ v₁} A] in
/-- For `i,j : Fin (n + 2)`, `i ≤ j` and an `(n + 2)`-chain `F`,
applying `M` to the transported face-face endpoint equality gives
`(coefficientFaceHom M j.succ F ≫ coefficientFaceHom M i ((nerve C).δ j.succ F)) ≫
eqToHom _ = coefficientFaceHom M i.castSucc F ≫ coefficientFaceHom M j ((nerve C).δ i.castSucc F)`.
The transport is the image of `SSet.δ_comp_δ_apply hij F` under `K ↦ M.obj K.left`. -/
theorem coefficientFaceHom_faceFace {n : ℕ} (i j : Fin (n + 2))
    (hij : i ≤ j) (F : ComposableArrows C (n + 2)) :
    (coefficientFaceHom M j.succ F ≫
        coefficientFaceHom M i ((nerve C).δ j.succ F)) ≫
      eqToHom (congrArg (fun K : ComposableArrows C n ↦ M.obj K.left)
        (SSet.δ_comp_δ_apply (S := nerve C) hij F)) =
    coefficientFaceHom M i.castSucc F ≫
      coefficientFaceHom M j ((nerve C).δ i.castSucc F) := by
  have h := congrArg M.map (faceLeftHom_faceLeftHom i j hij F)
  simpa only [coefficientFaceHom, Functor.map_comp, eqToHom_map,
    Category.assoc] using h

/-- For equal `n`-chains `h : F = G`, transport along
`congrArg (coefficientBarFamily M n) h` followed by the `G`-summand inclusion is the
`F`-summand inclusion: `eqToHom _ ≫ coefficientBarι M G = coefficientBarι M F`. -/
theorem eqToHom_comp_coefficientBarι {n : ℕ}
    {F G : ComposableArrows C n} (h : F = G) :
    eqToHom (congrArg (coefficientBarFamily M n) h) ≫
        coefficientBarι M G = coefficientBarι M F := by
  simpa only [coefficientBarι] using
    Sigma.eqToHom_comp_ι (coefficientBarFamily M n) h.symm

/-- For `i,j : Fin (n + 2)` with `i ≤ j`, the two face composites
from degree `n + 2` to degree `n` agree:
`coefficientBarFace M j.succ ≫ coefficientBarFace M i =
coefficientBarFace M i.castSucc ≫ coefficientBarFace M j`. -/
theorem coefficientBarFace_comp_face {n : ℕ} (i j : Fin (n + 2))
    (hij : i ≤ j) :
    coefficientBarFace M j.succ ≫ coefficientBarFace M i =
      coefficientBarFace M i.castSucc ≫ coefficientBarFace M j := by
  simpa only [coefficientBarSimplicial_δ, coefficientBarSimplicial_obj] using
    (coefficientBarSimplicial M).δ_comp_δ hij

end CategoryTheory.CategoryHomology

end
