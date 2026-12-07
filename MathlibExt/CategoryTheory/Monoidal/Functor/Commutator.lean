/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Monoidal.NatIso.TensorCompatibility

/-!
# Transport of commutator isomorphisms by a monoidal functor

An arbitrary commutator isomorphism can be transported using the fixed
strong monoidal constraints. A natural isomorphism satisfying its ordinary
tensor equation intertwines these transported commutators.
-/

@[expose] public section

namespace CategoryTheory.Functor.Monoidal

open MonoidalCategory

universe uA vA uB vB

variable {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {B : Type uB} [Category.{vB} B] [MonoidalCategory B]

/-- Commutator transported by the fixed strong monoidal constraints. -/
noncomputable def commutatorIso (H : A ⥤ B) [H.Monoidal]
    (X Y : A) (κ : X ⊗ Y ≅ Y ⊗ X) :
    H.obj X ⊗ H.obj Y ≅ H.obj Y ⊗ H.obj X :=
  Functor.Monoidal.μIso H X Y ≪≫ H.mapIso κ ≪≫
    (Functor.Monoidal.μIso H Y X).symm

/-- A tensor-compatible natural Iso intertwines any commutator.
The premise is the ordinary tensor natural-transformation law, not a braid law. -/
theorem commutatorIso_naturality
    {H K : A ⥤ B} [H.Monoidal] [K.Monoidal] (m : H ≅ K)
    (hTensor : NatIso.IsTensorCompatible m)
    (X Y : A) (κ : X ⊗ Y ≅ Y ⊗ X) :
    commutatorIso H X Y κ ≪≫ tensorIso (m.app Y) (m.app X) =
      tensorIso (m.app X) (m.app Y) ≪≫ commutatorIso K X Y κ := by
  let μHX := Functor.Monoidal.μIso H X Y
  let μHY := Functor.Monoidal.μIso H Y X
  let μKX := Functor.Monoidal.μIso K X Y
  let μKY := Functor.Monoidal.μIso K Y X
  let tXY := tensorIso (m.app X) (m.app Y)
  let tYX := tensorIso (m.app Y) (m.app X)
  have hμXY : μHX.hom ≫ (m.app (X ⊗ Y)).hom = tXY.hom ≫ μKX.hom :=
    hTensor X Y
  have hμYX : μHY.hom ≫ (m.app (Y ⊗ X)).hom = tYX.hom ≫ μKY.hom :=
    hTensor Y X
  have hδYX : μHY.inv ≫ tYX.hom = (m.app (Y ⊗ X)).hom ≫ μKY.inv := by
    apply (cancel_epi μHY.hom).mp
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    rw [hμYX]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hn : H.map κ.hom ≫ (m.app (Y ⊗ X)).hom =
      (m.app (X ⊗ Y)).hom ≫ K.map κ.hom :=
    m.hom.naturality κ.hom
  apply Iso.ext
  change (μHX.hom ≫ H.map κ.hom ≫ μHY.inv) ≫ tYX.hom =
    tXY.hom ≫ (μKX.hom ≫ K.map κ.hom ≫ μKY.inv)
  calc
    _ = μHX.hom ≫ H.map κ.hom ≫
        ((m.app (Y ⊗ X)).hom ≫ μKY.inv) := by
      simpa only [Category.assoc] using
        congrArg (fun z => μHX.hom ≫ H.map κ.hom ≫ z) hδYX
    _ = μHX.hom ≫ (H.map κ.hom ≫ (m.app (Y ⊗ X)).hom) ≫ μKY.inv := by
      simp only [Category.assoc]
    _ = μHX.hom ≫ ((m.app (X ⊗ Y)).hom ≫ K.map κ.hom) ≫ μKY.inv := by
      rw [hn]
    _ = (μHX.hom ≫ (m.app (X ⊗ Y)).hom) ≫ K.map κ.hom ≫ μKY.inv := by
      simp only [Category.assoc]
    _ = _ := by
      rw [hμXY]
      simp only [Category.assoc]

end CategoryTheory.Functor.Monoidal
