/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import MathlibExt.CategoryTheory.DGSource.CochainTensorSummands
public import Mathlib.Tactic

/-!
# The two-term integral boundary disk

The integral cochain disk is concentrated in degrees zero and one with
identity differential. Its degree-zero coordinate functional is a map
to the tensor-unit complex, and its degree-one cycle is a map from the
single complex in degree one. Its first homology is zero because the
incoming differential is an isomorphism.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HomologicalComplex.HomologyCoalgebra.PrimitiveBoundaryExample

local notation "MC" => ModuleCat.{0} ℤ
local notation "CC" => CochainComplex MC ℤ
local notation "c" => ComplexShape.up ℤ

private theorem tensorHom_add_right {A B X Y : CC} (f : A ⟶ B) (g h : X ⟶ Y) :
    HomologicalComplex.tensorHom f (g + h) =
      HomologicalComplex.tensorHom f g + HomologicalComplex.tensorHom f h := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  simp only [HomologicalComplex.add_f_apply, Preadditive.comp_add,
    HomologicalComplex.ι_tensorHom, MonoidalPreadditive.tensor_add, Preadditive.add_comp]

private theorem tensorHom_add_left {A B X Y : CC} (f g : A ⟶ B) (h : X ⟶ Y) :
    HomologicalComplex.tensorHom (f + g) h =
      HomologicalComplex.tensorHom f h + HomologicalComplex.tensorHom g h := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  simp only [HomologicalComplex.add_f_apply, Preadditive.comp_add,
    HomologicalComplex.ι_tensorHom, MonoidalPreadditive.add_tensor, Preadditive.add_comp]

/-- Tensoring cochain maps is additive in each variable. -/
instance cochainMonoidalPreadditive : MonoidalPreadditive CC where
  whiskerLeft_zero := by
    intro A X Y
    change HomologicalComplex.tensorHom (𝟙 A) (0 : X ⟶ Y) = 0
    have h := tensorHom_add_right (𝟙 A) (0 : X ⟶ Y) 0
    exact add_left_cancel (by simpa only [zero_add, add_zero] using h.symm)
  zero_whiskerRight := by
    intro A X Y
    change HomologicalComplex.tensorHom (0 : X ⟶ Y) (𝟙 A) = 0
    have h := tensorHom_add_left (0 : X ⟶ Y) 0 (𝟙 A)
    exact add_left_cancel (by simpa only [zero_add, add_zero] using h.symm)
  whiskerLeft_add := by
    intro A X Y f g
    exact tensorHom_add_right (𝟙 A) f g
  add_whiskerRight := by
    intro A X Y f g
    exact tensorHom_add_left f g (𝟙 A)

private def diskObject (n : ℤ) : MC := if n = 0 ∨ n = 1 then 𝟙_ MC else 0

private def diskDifferential (n : ℤ) : diskObject n ⟶ diskObject (n + 1) := by
  by_cases hn : n = 0
  · subst n
    simpa only [diskObject, zero_add, if_pos (Or.inl rfl), if_pos (Or.inr rfl)]
      using (𝟙 (𝟙_ MC))
  · exact 0

/-- The integral disk ℤ ⟶ ℤ with identity differential in degrees zero and one. -/
def disk : CC := CochainComplex.of diskObject diskDifferential (by
  intro n
  by_cases hn : n = 0
  · subst n
    simp [diskDifferential]
  · simp [diskDifferential, hn])

def diskZeroIso : disk.X 0 ≅ 𝟙_ MC := eqToIso (by simp [disk, diskObject])
def diskOneIso : disk.X 1 ≅ 𝟙_ MC := eqToIso (by simp [disk, diskObject])

/-- The differential from degree zero to degree one is the identity under the disk coordinate
isomorphisms. -/
theorem disk_d01 : diskZeroIso.inv ≫ disk.d 0 1 ≫ diskOneIso.hom = 𝟙 (𝟙_ MC) := by
  simp [disk, CochainComplex.of.d, diskDifferential, diskObject, diskZeroIso, diskOneIso]

/-- The outgoing differential from the degree-one disk term is zero. -/
theorem disk_d12 : disk.d 1 2 = 0 := by simp [disk, CochainComplex.of.d, diskDifferential]

/-- The tensor-unit cochain complex, concentrated in degree zero. -/
abbrev unitComplex : CC := 𝟙_ CC

/-- The single cochain complex in degree one. -/
abbrev degreeOne : CC := (HomologicalComplex.single MC c 1).obj (𝟙_ MC)

/-- The degree-zero coordinate functional from the disk to the tensor-unit complex. -/
def diskFunctional : disk ⟶ unitComplex :=
  HomologicalComplex.mkHomToSingle diskZeroIso.hom (by
    intro i hi
    have h : i = -1 := by simp only [ComplexShape.up_Rel] at hi; omega
    subst i
    simp [disk, CochainComplex.of.d, diskDifferential])

/-- The functional is degreewise epimorphic, even though it has no chain-map section. -/
instance diskFunctional_epi : Epi diskFunctional := epi_of_epi_f _ (by
  intro n
  by_cases hn : n = 0
  · subst n
    letI : IsIso (diskFunctional.f 0) := by
      rw [diskFunctional, HomologicalComplex.mkHomToSingle_f]
      infer_instance
    infer_instance
  · have hz : IsZero (unitComplex.X n) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ MC) n hn
    exact ⟨fun _ a b _ => hz.eq_of_src a b⟩)

/-- The disk's degree-one cycle as a map from the single complex in degree one. -/
def diskCycle : degreeOne ⟶ disk :=
  HomologicalComplex.mkHomFromSingle diskOneIso.inv (by
    intro j hj
    have h : j = 2 := by simp only [ComplexShape.up_Rel] at hj; omega
    subst j
    rw [disk_d12, comp_zero])

/-- The degree-one cycle has zero image under the degree-zero functional. -/
@[reassoc (attr := simp)]
theorem diskCycle_functional : diskCycle ≫ diskFunctional = 0 := by
  ext n
  by_cases hn : n = 0
  · subst n
    exact (HomologicalComplex.isZero_single_obj_X c 1 (𝟙_ MC) 0 (by norm_num)).eq_of_src _ _
  · exact (HomologicalComplex.isZero_single_obj_X c 0 (𝟙_ MC) n hn).eq_of_tgt _ _

/-- The disk has zero first homology because its incoming differential is an isomorphism. -/
theorem disk_homology_one_isZero : IsZero (disk.homology 1) := by
  let S : ShortComplex MC := ShortComplex.mk (disk.d 0 1) (disk.d 1 2) (disk.d_comp_d 0 1 2)
  let e : disk.X 0 ≅ disk.X 1 := diskZeroIso ≪≫ diskOneIso.symm
  have he : e.hom = disk.d 0 1 := by
    apply (cancel_epi diskZeroIso.inv).mp
    apply (cancel_mono diskOneIso.hom).mp
    simpa only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id] using disk_d01.symm
  letI : IsIso S.f := by change IsIso (disk.d 0 1); rw [← he]; infer_instance
  have hs : S.Exact := (S.exact_iff_epi disk_d12).mpr inferInstance
  have hz : IsZero S.homology := S.exact_iff_isZero_homology.mp hs
  let q : disk.homology 1 ≅ S.homology :=
    disk.homologyIsoSc' 0 1 2 (c.prev_eq' (by norm_num [ComplexShape.up_Rel]))
      (c.next_eq' (by norm_num [ComplexShape.up_Rel]))
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_mono q.hom).mp
  simpa only [Category.id_comp, zero_comp] using hz.eq_of_tgt q.hom 0

/-- The degree-one disk cycle has zero homology image. -/
theorem diskCycle_homology_zero : homologyMap diskCycle 1 = 0 :=
  disk_homology_one_isZero.eq_of_tgt _ _

end HomologicalComplex.HomologyCoalgebra.PrimitiveBoundaryExample
