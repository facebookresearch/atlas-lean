/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.RelativeTensorBarFaces
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Algebra.Module.NatInt

/-!
# Distinct interior positions on noncommuting integral bar words

Take the matrix algebra M₂(ℤ), its regular right and left coefficient modules, and the
degree-three word E₀₁,E₁₀,E₀₁. The two interior faces give E₀₀,E₀₁ and E₀₁,E₁₁.
An actual nested tensor-coordinate reader gives 1 on the first face and 0 on the second.
Reversing the first adjacent product gives 0, so the reader detects both the selected
position and multiplication order. All values use the public general-degree face map.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory MulOpposite
open ModuleCat.RelativeTensorBar
open scoped TensorProduct

namespace MathlibExtTest.RelativeTensorBarInterior

private abbrev R := Matrix (Fin 2) (Fin 2) ℤ
private abbrev M : ModuleCat.{0} Rᵐᵒᵖ := ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ
private abbrev N : ModuleCat.{0} R := ModuleCat.of R R
private abbrev Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

private def e (i j : Fin 2) : R := Matrix.stdBasisMatrix i j 1
private def word : Fin 3 → R := ![e 0 1, e 1 0, e 0 1]
private def m : M := op (1 : R)
private def y : N := 1

/-- An additive integer reader is linear for the actual module action by native uniqueness of ℤ-scalars. -/
private def integerRead (A : ModuleCat.{0} ℤ) (f : A →+ ℤ) : A ⟶ Z :=
  ModuleCat.ofHom {
    toFun := f
    map_add' := f.map_add
    map_smul' n a := by
      change f ((inferInstance : Module ℤ A).smul n a) = n • f a
      rw [Module.int_smul_eq_zsmul]
      exact f.map_zsmul a n }

private def right00 : rightUnderlying ℤ R M ⟶ Z := integerRead _ {
  toFun := fun a => a.unop 0 0
  map_zero' := rfl
  map_add' := fun _ _ => rfl }

private def algebraEntry (i j : Fin 2) : ringUnderlying ℤ R ⟶ Z := integerRead _ {
  toFun := fun a => a i j
  map_zero' := rfl
  map_add' := fun _ _ => rfl }

private def left00 : leftUnderlying ℤ R N ⟶ Z := integerRead _ {
  toFun := fun a => a 0 0
  map_zero' := rfl
  map_add' := fun _ _ => rfl }

private def innerRead : ringUnderlying ℤ R ⊗ leftUnderlying ℤ R N ⟶ Z :=
  (algebraEntry 0 1 ⊗ₘ left00) ≫ (λ_ Z).hom

private def middleRead : ringUnderlying ℤ R ⊗ (ringUnderlying ℤ R ⊗ leftUnderlying ℤ R N) ⟶ Z :=
  (algebraEntry 0 0 ⊗ₘ innerRead) ≫ (λ_ Z).hom

private def read2 : (literalBar ℤ R M N).obj (Opposite.op (SimplexCategory.mk 2)) ⟶ Z :=
  (right00 ⊗ₘ middleRead) ≫ (λ_ Z).hom

private theorem read2_barPure (a : Fin 2 → R) :
    read2.hom (barPure ℤ R M N 2 m a y) =
      m.unop 0 0 * (a 0 0 0 * (a 1 0 1 * y 0 0)) := by
  rw [barPure_val, powerPure_two]
  simp only [read2, middleRead, innerRead, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
    Int.smul_eq_mul, right00, algebraEntry, left00, integerRead]

private def face (j : Fin 2) : (literalBar ℤ R M N).obj (Opposite.op (SimplexCategory.mk 2)) :=
  ((literalBar ℤ R M N).map (SimplexCategory.δ j.succ.castSucc).op).hom
    (barPure ℤ R M N 3 m word y)

private theorem merge_zero : mergeTuple word (0 : Fin 2) = ![e 0 0, e 0 1] := by decide
private theorem merge_one : mergeTuple word (1 : Fin 2) = ![e 0 1, e 1 1] := by decide

private theorem read_face_zero : read2.hom (face 0) = 1 := by
  rw [face, barPure_d_interior, merge_zero, read2_barPure]
  decide

private theorem read_face_one : read2.hom (face 1) = 0 := by
  rw [face, barPure_d_interior, merge_one, read2_barPure]
  decide

example : read2.hom (face 0) = 1 := read_face_zero

example : read2.hom (face 1) = 0 := read_face_one

example : face 0 ≠ face 1 := by
  intro h
  have hr := congrArg read2.hom h
  rw [read_face_zero, read_face_one] at hr
  exact (by decide : (1 : ℤ) ≠ 0) hr

example : read2.hom (barPure ℤ R M N 2 m ![e 1 0 * e 0 1, e 0 1] y) = 0 := by
  rw [read2_barPure]
  decide

end MathlibExtTest.RelativeTensorBarInterior
