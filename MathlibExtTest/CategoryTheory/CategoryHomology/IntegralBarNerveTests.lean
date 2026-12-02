/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.CategoryHomology.BarConstruction
import MathlibExt.CategoryTheory.CategoryHomology.Basic
import MathlibExt.CategoryTheory.ComposableArrows.PrecompFaces
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Tactic.NormNum

/-!
# Integral coefficient faces and nonidentity nerve maps

The coefficient diagram on the four-object ordered category has value ℤ at
every object and multiplies by 2 to the power of the distance along each arrow.
An actual two-arrow chain detects the first face, the final face and a
degeneracy. Prepending a nonidentity arrow distinguishes the exceptional first
tail face from the later faces. A natural transformation from the identity to
the constant terminal-object functor exercises category-homology naturality.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.CategoryHomology
open scoped Simplicial

namespace IntegralBarNerveTests

private abbrev C := Fin 4
private abbrev A := ModuleCat.{0} ℤ
private abbrev Z : A := ModuleCat.of ℤ ℤ

private abbrev M : C ⥤ A where
  obj _ := Z
  map {x y} _ := (2 : ℤ) ^ (y.val - x.val) • 𝟙 Z
  map_id _ := by simp
  map_comp {x y z} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change 2 ^ (z.val - x.val) * a =
      2 ^ (z.val - y.val) * (2 ^ (y.val - x.val) * a)
    have hf : x.val ≤ y.val := leOfHom f
    have hg : y.val ≤ z.val := leOfHom g
    have h : z.val - x.val = (z.val - y.val) + (y.val - x.val) := by omega
    rw [h, pow_add]
    ring

private abbrev f : (0 : C) ⟶ (1 : C) := homOfLE (by decide)
private abbrev g : (1 : C) ⟶ (2 : C) := homOfLE (by decide)
private abbrev h : (2 : C) ⟶ (3 : C) := homOfLE (by decide)
private abbrev F : ComposableArrows C 2 := ComposableArrows.mk₂ g h

private abbrev detector (n : ℕ) : coefficientBarObj M n ⟶ Z :=
  Sigma.desc (fun _ => 𝟙 Z)

private lemma summand_detector {n : ℕ} (K : ComposableArrows C n) :
    coefficientBarι M K ≫ detector n = 𝟙 Z :=
  Sigma.ι_comp_desc _ K

example : (M.map g).hom (1 : ℤ) = 2 := by
  change 2 ^ (2 - 1) * (1 : ℤ) = 2
  norm_num

example : (coefficientBarι M F ≫ coefficientBarFace M (0 : Fin 3) ≫ detector 1).hom
    (1 : ℤ) = 2 := by
  rw [coefficientBarι_face_zero_assoc, summand_detector, Category.comp_id]
  change 2 ^ (2 - 1) * (1 : ℤ) = 2
  norm_num

example : (coefficientBarι M F ≫ coefficientBarFace M (2 : Fin 3) ≫ detector 1).hom
    (1 : ℤ) = 1 := by
  rw [coefficientBarι_face_assoc, summand_detector, Category.comp_id]
  have hc : coefficientFaceHom M (2 : Fin 3) F = 𝟙 Z := by
    change M.map (F.map (𝟙 (0 : Fin 3))) = 𝟙 Z
    rw [F.map_id, M.map_id]
  rw [hc]
  rfl

example : (coefficientBarι M F ≫ coefficientBarDegeneracy M (0 : Fin 3) ≫ detector 3).hom
    (1 : ℤ) = 1 := by
  rw [coefficientBarι_degeneracy_assoc, summand_detector, Category.comp_id]
  have hc : coefficientDegeneracyHom M (0 : Fin 3) F = 𝟙 Z := by
    change M.map (F.map (𝟙 (0 : Fin 3))) = 𝟙 Z
    rw [F.map_id, M.map_id]
  rw [hc]
  rfl

private lemma first_prepend :
    ((nerve C).δ (1 : Fin 4) (F.precomp f)).map' (n := 2) 0 1 = f ≫ g := by
  rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
    ComposableArrows.nerve_δ_succ_precomp, nerve.faceLeftHom_zero]
  rfl

private lemma later_prepend :
    ((nerve C).δ (2 : Fin 4) (F.precomp f)).map' (n := 2) 0 1 = f := by
  rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
    ComposableArrows.nerve_δ_succ_precomp]
  change f ≫ F.map (𝟙 (0 : Fin 3)) = f
  rw [F.map_id, Category.comp_id]

example : (M.map (((nerve C).δ (1 : Fin 4) (F.precomp f)).map' (n := 2) 0 1)).hom (1 : ℤ) = 4 := by
  rw [first_prepend]
  change 2 ^ (2 - 0) * (1 : ℤ) = 4
  norm_num

example : (M.map (((nerve C).δ (2 : Fin 4) (F.precomp f)).map' (n := 2) 0 1)).hom (1 : ℤ) = 2 := by
  rw [later_prepend]
  change 2 ^ (1 - 0) * (1 : ℤ) = 2
  norm_num

example : coefficientBarι M F ≫ (coefficientBarComplex M).d 2 1 ≫
    (coefficientBarComplex M).d 1 0 = 0 := by
  rw [Category.assoc, (coefficientBarComplex M).d_comp_d, comp_zero]

private abbrev terminalFunctor : C ⥤ C := (Functor.const C).obj (3 : C)
private def toTerminal : 𝟭 C ⟶ terminalFunctor where
  app x := homOfLE (Fin.le_last x)
  naturality {x y} u := Subsingleton.elim _ _

example : (categoryHomologyFunctor A Z 0).map (𝟭 C).toCatHom =
    (categoryHomologyFunctor A Z 0).map terminalFunctor.toCatHom :=
  categoryHomologyMap_eq_of_natTrans A toTerminal Z 0

example : (categoryHomologyFunctor A Z 0).obj (Cat.of C) = (nerve C).homology Z 0 :=
  categoryHomologyFunctor_obj A Z 0 (Cat.of C)

end IntegralBarNerveTests
