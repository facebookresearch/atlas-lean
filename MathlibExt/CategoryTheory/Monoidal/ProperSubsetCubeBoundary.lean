/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.FiniteCube
public import MathlibExt.AlgebraicTopology.SimplicialSet.ProperSubsetCutData
public import Mathlib.CategoryTheory.Limits.HasLimits

/-!
# The original proper-cut boundary and the finite cube boundary

Proper retained cuts below the full finite set and proper faces of the
original finite cube have the same original subsets and inclusion maps.
The constructed equivalence retains the empty face and degree zero.
Its colimit comparison identifies the whole attaching arrow, including
every original boundary leg, without a supplied diagram or arrow Iso.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace CategoryTheory.MonoidalCategory.ProperSubsetCubeBoundary

/-- The original retained-cut category below the full set of positions. -/
abbrev Index (n : ℕ) := SSet.RezkProperSubset.Proper (Finset.univ : Finset (Fin n))

/-- The same original subset is a proper finite-cube face. -/
def toPunctured (n : ℕ) : Index n ⥤ FiniteCube.Punctured n where
  obj S := ⟨S.1, (Finset.ssubset_iff_subset_ne.mp S.2).2⟩
  map f := homOfLE (leOfHom f)

/-- A proper finite-cube face is the same original retained cut. -/
def fromPunctured (n : ℕ) : FiniteCube.Punctured n ⥤ Index n where
  obj S := ⟨S.1, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, S.2⟩⟩
  map f := homOfLE (leOfHom f)

/-- The two full original categories are equivalent by their literal subset labels. -/
def indexEquivalence (n : ℕ) : Index n ≌ FiniteCube.Punctured n where
  functor := toPunctured n
  inverse := fromPunctured n
  unitIso := NatIso.ofComponents (fun S => eqToIso (Subtype.ext rfl))
    (by intro S U f; exact Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun S => eqToIso (Subtype.ext rfl))
    (by intro S U f; exact Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- Enter each original retained cut into the full original finite cube. -/
def inclusion (n : ℕ) : Index n ⥤ FiniteCube.Index n where
  obj S := S.1
  map f := homOfLE (leOfHom f)

variable {C : Type u} [Category.{v} C] {n : ℕ}

/-- The restriction retains every original cube coefficient and face map. -/
abbrev diagram (F : FiniteCube.Index n ⥤ C) : Index n ⥤ C := inclusion n ⋙ F

/-- The original top-vertex arrows form the actual proper-cut cocone. -/
def cocone (F : FiniteCube.Index n ⥤ C) : Cocone (diagram F) where
  pt := F.obj Finset.univ
  ι :=
    { app S := F.map (homOfLE (Finset.subset_univ S.1))
      naturality := by
        intro S U f
        change F.map (homOfLE (leOfHom f)) ≫
          F.map (homOfLE (Finset.subset_univ U.1)) =
            F.map (homOfLE (Finset.subset_univ S.1)) ≫ 𝟙 _
        rw [Category.comp_id, ← F.map_comp]
        exact congrArg F.map (Subsingleton.elim _ _) }

variable (F : FiniteCube.Index n ⥤ C)
  [HasColimit (diagram F)] [HasColimit (FiniteCube.punctured F)]

/-- The actual original proper-cut boundary descends all the original top legs. -/
def boundaryMap : colimit (diagram F) ⟶ F.obj Finset.univ :=
  colimit.desc _ (cocone F)

omit [HasColimit (FiniteCube.punctured F)] in
/-- Every original retained-cut leg survives the actual descent. -/
@[reassoc]
theorem boundaryMap_ι (S : Index n) :
    colimit.ι (diagram F) S ≫ boundaryMap F =
      F.map (homOfLE (Finset.subset_univ S.1)) :=
  colimit.ι_desc (cocone F) S

/-- The actual complete triangle of original functors retains the same subsets and maps. -/
def decompositionIso :
    (indexEquivalence n).functor ⋙ FiniteCube.punctured F ≅ diagram F :=
  NatIso.ofComponents (fun S => Iso.refl (F.obj S.1)) (by
    intro S U f
    change F.map (homOfLE (leOfHom f)) ≫ 𝟙 (F.obj U.1) =
      𝟙 (F.obj S.1) ≫ F.map (homOfLE (leOfHom f))
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Reindexing keeps the same complete original cube diagram. -/
def boundaryIso : colimit (diagram F) ≅ FiniteCube.boundary F :=
  HasColimit.isoOfEquivalence (indexEquivalence n) (decompositionIso F)

/-- The colimit comparison keeps the original subset-labelled boundary injection. -/
@[reassoc]
theorem boundaryIso_ι (S : Index n) :
    colimit.ι (diagram F) S ≫ (boundaryIso F).hom =
      FiniteCube.boundaryι F ((toPunctured n).obj S) := by
  let i : F.obj S.1 ⟶ colimit (diagram F) := colimit.ι (diagram F) S
  let j : F.obj S.1 ⟶ FiniteCube.boundary F :=
    FiniteCube.boundaryι F ((toPunctured n).obj S)
  let c : colimit (diagram F) ≅ FiniteCube.boundary F := boundaryIso F
  have h := HasColimit.ι_isoOfEquivalence_hom (indexEquivalence n)
    (decompositionIso F) S
  change i ≫ c.hom = 𝟙 (F.obj S.1) ≫ j at h
  exact h.trans (Category.id_comp j)

/-- Reindexing preserves the full original attaching map. -/
@[reassoc]
theorem boundaryIso_toTop :
    (boundaryIso F).hom ≫ FiniteCube.boundaryToTop F = boundaryMap F := by
  apply colimit.hom_ext
  intro S
  let V : C := F.obj S.1
  let i : V ⟶ colimit (diagram F) := colimit.ι (diagram F) S
  let j : V ⟶ FiniteCube.boundary F := FiniteCube.boundaryι F ((toPunctured n).obj S)
  let c : colimit (diagram F) ⟶ FiniteCube.boundary F := (boundaryIso F).hom
  let t : FiniteCube.boundary F ⟶ F.obj Finset.univ := FiniteCube.boundaryToTop F
  let b : colimit (diagram F) ⟶ F.obj Finset.univ := boundaryMap F
  let m : V ⟶ F.obj Finset.univ := F.map (homOfLE (Finset.subset_univ S.1))
  have hι : i ≫ c = j := boundaryIso_ι F S
  have ht : j ≫ t = m := FiniteCube.boundaryι_boundaryToTop F ((toPunctured n).obj S)
  have hb : i ≫ b = m := boundaryMap_ι F S
  change i ≫ (c ≫ t) = i ≫ b
  exact (Category.assoc i c t).symm.trans
    ((congrArg (fun k : V ⟶ FiniteCube.boundary F => k ≫ t) hι).trans (ht.trans hb.symm))

/-- The whole original proper-cut attaching arrow is the finite-cube boundary arrow. -/
def boundaryArrowIso : Arrow.mk (boundaryMap F) ≅ Arrow.mk (FiniteCube.boundaryToTop F) :=
  Arrow.isoMk (boundaryIso F) (Iso.refl _) (by
    exact (boundaryIso_toTop F).trans (Category.comp_id _).symm)

end CategoryTheory.MonoidalCategory.ProperSubsetCubeBoundary
