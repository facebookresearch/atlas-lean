/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.CommonBaseCones
import MathlibExt.AlgebraicTopology.SingularHomology.CommonBaseCones.Empty
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Zero
import Mathlib.Algebra.Category.Grp.Biproducts

/-! # One cone, two cones, a theta graph, and the exceptional empty base -/

noncomputable section
open CategoryTheory Limits AlgebraicTopology CommonBaseCones
namespace CommonBaseConesTest

-- With no extra pages every positive reduced group vanishes.
example (X : TopCat.{0}) [Nonempty X] (R : AddCommGrpCat.{0}) (n : ℕ) :
    IsZero (reducedSingularHomology AddCommGrpCat R (n + 1) (TopCat.of (book X 0))) := by
  let F := fun _ : Fin 0 => reducedSingularHomology AddCommGrpCat.{0} R n X
  have h : IsZero (∐ F) := (IsZero.iff_id_eq_zero _).mpr (by
    apply Sigma.hom_ext; intro i; exact i.elim0)
  exact h.of_iso (homology X 0 R n)

-- With one extra page, the cap transfer is an isomorphism, not just an injection.
example (X : TopCat.{0}) [Nonempty X] (R : AddCommGrpCat.{0}) (n : ℕ) :
    IsIso (fromPage X 1 R n 0) := by
  let F := fun _ : Fin 1 => reducedSingularHomology AddCommGrpCat.{0} R n X
  have h : IsIso (Sigma.ι F 0) := ⟨Sigma.desc (fun _ => 𝟙 _), by simp, by
    apply Sigma.hom_ext; intro i; rw [Subsingleton.elim i 0]; simp⟩
  have e := fromPage_homology X 1 R n 0
  have : IsIso (fromPage X 1 R n 0 ≫ (homology X 1 R n).hom) := e ▸ h
  exact IsIso.of_isIso_comp_right (fromPage X 1 R n 0) (homology X 1 R n).hom

-- On a two-point base three cones form three arcs sharing both endpoints. Read the
-- two independent signed coordinates, with the same north-minus-south orientation.
local instance : Nonempty (TopCat.sphere.{0} 0) := ⟨ULift.up (northPt 0)⟩

private def marked (i : Fin 2) : AddCommGrpCat.of ℤ ⟶ reducedSingularHomology AddCommGrpCat
    (AddCommGrpCat.of ℤ) 1 (TopCat.of (book (TopCat.sphere.{0} 0) 2)) :=
  (sphereZeroReducedH0Iso (AddCommGrpCat.of ℤ)).inv ≫
    fromPage (TopCat.sphere 0) 2 (AddCommGrpCat.of ℤ) 0 i
private def readCoord (j : Fin 2) : reducedSingularHomology AddCommGrpCat (AddCommGrpCat.of ℤ) 1
    (TopCat.of (book (TopCat.sphere.{0} 0) 2)) ⟶ AddCommGrpCat.of ℤ :=
  (homology (TopCat.sphere 0) 2 (AddCommGrpCat.of ℤ) 0).hom ≫
    Sigma.desc (fun i : Fin 2 => if i = j then (sphereZeroReducedH0Iso (AddCommGrpCat.of ℤ)).hom
      else 0)
private lemma kronecker (i j : Fin 2) : marked i ≫ readCoord j = if i = j then 𝟙 _ else 0 := by
  simp only [marked, readCoord, Category.assoc, fromPage_homology_assoc, Sigma.ι_comp_desc]
  split_ifs <;> simp

example : let z := marked 0 (-2) + marked 1 3
    readCoord 0 z = -2 ∧ readCoord 1 z = 3 := by
  intro z
  have val (i j : Fin 2) (t : ℤ) : readCoord j (marked i t) = if i = j then t else 0 := by
    rw [← ConcreteCategory.comp_apply, kronecker]; split_ifs <;> rfl
  change readCoord 0 (_ + _) = -2 ∧ readCoord 1 (_ + _) = 3
  simp [map_add, val]

-- The three apices are three different points even when the common base is empty.
-- In this case the group of rank two is in degree zero, not degree one.
example :
    let X := TopCat.of PEmpty.{1}
    Nonempty (Fin 3 ≃ₜ book X 2) ∧
      Nonempty (reducedSingularHomology AddCommGrpCat (AddCommGrpCat.of ℤ) 0
        (TopCat.of (book X 2)) ≅ AddCommGrpCat.of (Fin 2 → ℤ)) ∧
      IsZero (reducedSingularHomology AddCommGrpCat (AddCommGrpCat.of ℤ) 1
        (TopCat.of (book X 2))) := by
  intro X
  let F := fun _ : Fin 2 => AddCommGrpCat.of ℤ
  exact ⟨⟨emptyBase X 2⟩, ⟨empty_zero X 2 (AddCommGrpCat.of ℤ) ≪≫
    (biproduct.isoCoproduct F).symm ≪≫ AddCommGrpCat.biproductIsoPi F⟩,
    empty_positive X 2 (AddCommGrpCat.of ℤ) 0⟩

end CommonBaseConesTest
