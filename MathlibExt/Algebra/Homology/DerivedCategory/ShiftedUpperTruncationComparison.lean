/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public meta import Lean.Elab.Tactic.Omega

/-!
# Shift first and smart truncate second

The actual cochain smart truncation represents the native derived-category
truncation. The comparison is earned from the original short exact truncation
sequence and its actual quotient comparison to the complementary smart
truncation. Its inclusion and naturality squares retain the original maps.

The native localization shift comparison then identifies the cochain input
`(A⟦s⟧).truncLE b` with the literal derived input `τ≤b(A⟦s⟧)`. No lower bound
on the terms or cohomology of `A` is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex

variable (C : Type uC) [Category.{vC} C] [Abelian C]

/-- The existing cochain shift functor followed by the existing smart upper truncation. -/
def shiftedUpperTruncationFunctor (s b : ℤ) : CochainComplex C ℤ ⥤ CochainComplex C ℤ :=
  CategoryTheory.shiftFunctor (CochainComplex C ℤ) s ⋙
    (ComplexShape.embeddingUpIntLE b).truncLEFunctor C

/-- The actual smart-truncation inclusion into the shifted original input. -/
def shiftedUpperTruncationInclusion (s b : ℤ) :
    shiftedUpperTruncationFunctor C s b ⟶ CategoryTheory.shiftFunctor (CochainComplex C ℤ) s where
  app K := (K⟦s⟧).ιTruncLE b
  naturality {K L} f := CochainComplex.ιTruncLE_naturality
    ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) s).map f) b

variable {C} [HasDerivedCategory.{wC} C]

local notation "Q" => (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C)
local notation "t" => DerivedCategory.TStructure.t (C := C)

private theorem isIso_truncLE_Q_map_ιTruncLE (K : CochainComplex C ℤ) (b : ℤ) :
    IsIso (((t).truncLE b).map ((Q).map (K.ιTruncLE b))) := by
  let hS := K.shortComplexTruncLE_shortExact b
  let v := K.shortComplexTruncLEX₃ToTruncGE b (b + 1) rfl
  let e := asIso ((Q).map v)
  have h₃ : (t).IsGE (DerivedCategory.triangleOfSES hS).obj₃ (b + 1) :=
    (t).isGE_of_iso e.symm (b + 1)
  exact (t).isIso₁_truncLE_map_of_isGE (DerivedCategory.triangleOfSES hS)
    (DerivedCategory.triangleOfSES_distinguished hS) b (b + 1) rfl h₃

/-- The actual cochain upper truncation computes the actual native derived truncation. -/
def upperTruncationDerivedIso (K : CochainComplex C ℤ) (b : ℤ) :
    (Q).obj (K.truncLE b) ≅ ((t).truncLE b).obj ((Q).obj K) := by
  letI := isIso_truncLE_Q_map_ιTruncLE K b
  exact (asIso (((t).truncLEι b).app ((Q).obj (K.truncLE b)))).symm ≪≫
    asIso (((t).truncLE b).map ((Q).map (K.ιTruncLE b)))

/-- The comparison retains the original cochain smart-truncation inclusion. -/
@[reassoc]
theorem upperTruncationDerivedIso_inclusion (K : CochainComplex C ℤ) (b : ℤ) :
    (upperTruncationDerivedIso K b).hom ≫ ((t).truncLEι b).app ((Q).obj K) =
      (Q).map (K.ιTruncLE b) := by
  change inv (((t).truncLEι b).app ((Q).obj (K.truncLE b))) ≫
    (((t).truncLE b).map ((Q).map (K.ιTruncLE b))) ≫
      ((t).truncLEι b).app ((Q).obj K) = _
  rw [Category.assoc, ((t).truncLEι b).naturality, ← Category.assoc,
    IsIso.inv_hom_id, Category.id_comp]

/-- The same comparison retains the actual cochain and derived truncation maps. -/
@[reassoc]
theorem upperTruncationDerivedIso_naturality
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (b : ℤ) :
    (Q).map (CochainComplex.truncLEMap f b) ≫ (upperTruncationDerivedIso L b).hom =
      (upperTruncationDerivedIso K b).hom ≫ ((t).truncLE b).map ((Q).map f) := by
  apply (t).to_truncLE_obj_ext
  calc
    ((Q).map (CochainComplex.truncLEMap f b) ≫ (upperTruncationDerivedIso L b).hom) ≫
        ((t).truncLEι b).app ((Q).obj L) =
      (Q).map (CochainComplex.truncLEMap f b) ≫ (Q).map (L.ιTruncLE b) := by
        rw [Category.assoc, upperTruncationDerivedIso_inclusion]
    _ = (Q).map (K.ιTruncLE b) ≫ (Q).map f := by
      rw [← (Q).map_comp, CochainComplex.ιTruncLE_naturality, (Q).map_comp]
    _ = ((upperTruncationDerivedIso K b).hom ≫ ((t).truncLE b).map ((Q).map f)) ≫
        ((t).truncLEι b).app ((Q).obj L) := by
      rw [Category.assoc, ((t).truncLEι b).naturality, ← Category.assoc,
        upperTruncationDerivedIso_inclusion]

/-- The native derived shift followed by native upper truncation. -/
def shiftedUpperDerivedTruncationFunctor (s b : ℤ) : DerivedCategory C ⥤ DerivedCategory C :=
  CategoryTheory.shiftFunctor (DerivedCategory C) s ⋙ (t).truncLE b

/-- The cochain shift is inside the cochain truncation, just as the derived shift
is inside the native derived truncation. -/
def shiftedUpperTruncationDerivedIso (K : CochainComplex C ℤ) (s b : ℤ) :
    (Q).obj ((shiftedUpperTruncationFunctor C s b).obj K) ≅
      (shiftedUpperDerivedTruncationFunctor s b).obj ((Q).obj K) :=
  upperTruncationDerivedIso (K⟦s⟧) b ≪≫
    ((t).truncLE b).mapIso (((Q).commShiftIso s).app K)

/-- The native shift comparison retains the actual truncation inclusion on both sides. -/
@[reassoc]
theorem shiftedUpperTruncationDerivedIso_inclusion
    (K : CochainComplex C ℤ) (s b : ℤ) :
    (shiftedUpperTruncationDerivedIso K s b).hom ≫
        ((t).truncLEι b).app (((Q).obj K)⟦s⟧) =
      (Q).map ((K⟦s⟧).ιTruncLE b) ≫ ((Q).commShiftIso s).hom.app K := by
  dsimp only [shiftedUpperTruncationDerivedIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [Category.assoc, ((t).truncLEι b).naturality, ← Category.assoc,
    upperTruncationDerivedIso_inclusion]

/-- Naturality uses the actual shift-then-truncation map on the original cochain input. -/
@[reassoc]
theorem shiftedUpperTruncationDerivedIso_naturality
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (s b : ℤ) :
    (Q).map ((shiftedUpperTruncationFunctor C s b).map f) ≫
        (shiftedUpperTruncationDerivedIso L s b).hom =
      (shiftedUpperTruncationDerivedIso K s b).hom ≫
        (shiftedUpperDerivedTruncationFunctor s b).map ((Q).map f) := by
  apply (t).to_truncLE_obj_ext
  rw [Category.assoc, shiftedUpperTruncationDerivedIso_inclusion,
    ← Category.assoc, ← (Q).map_comp, CochainComplex.ιTruncLE_naturality,
    (Q).map_comp, Category.assoc, ((Q).commShiftIso s).hom.naturality,
    ← Category.assoc, ← shiftedUpperTruncationDerivedIso_inclusion]
  rw [Category.assoc, ((t).truncLEι b).naturality]
  simp only [Category.assoc]

/-- The derived input is upper bounded at the chosen cut, for arbitrary original objects. -/
theorem shiftedUpperDerivedTruncationFunctor_obj_isLE
    (A : DerivedCategory C) (s b : ℤ) :
    ((shiftedUpperDerivedTruncationFunctor s b).obj A).IsLE b := by
  dsimp only [shiftedUpperDerivedTruncationFunctor, Functor.comp_obj]
  infer_instance

/-- Any pre-existing upper bound shifts by subtraction, with the native cochain convention. -/
theorem derivedShift_isLE (A : DerivedCategory C) (a s : ℤ) [A.IsLE a] :
    (A⟦s⟧).IsLE (a - s) :=
  (t).isLE_shift A a s (a - s) (by omega)

end CochainComplex
