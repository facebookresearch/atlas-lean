/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalRowHomologyCoordinates

/-!
# Bicomplex naturality of the actual signed-row homology coordinates

The existing total-row map of a bicomplex morphism intertwines the native
cycle, opcycle and homology coordinates. The proofs use the original cycle
inclusions and opcycle projections and the actual component formula for
`totalRowMap`. A supplied comparison square or an invertibility assumption
on the bicomplex map is unnecessary.

The signed-row factors are unchanged: the same outer degree and original
row degree occur on both sides of every square. These laws supply the
row-homology transport needed by finite-page comparison naturality.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}
  (φ : K ⟶ L)

/-- A bicomplex morphism preserves the actual total-row cycle coordinates.
The square follows by composing with the original row's monic cycle
inclusion and using the component formula of the existing total-row map. -/
@[reassoc]
theorem totalRowCyclesIso_hom_naturality (p q : ℕ) :
    HomologicalComplex.cyclesMap (totalRowMap φ p) (p + q) ≫
        (L.totalRowCyclesIso p q).hom =
      (K.totalRowCyclesIso p q).hom ≫ HomologicalComplex.cyclesMap (φ.f p) q := by
  apply (cancel_mono ((L.X p).iCycles q)).1
  simp only [Category.assoc, L.totalRowCyclesIso_hom_comp_iCycles,
    HomologicalComplex.cyclesMap_i_assoc, HomologicalComplex.cyclesMap_i,
    K.totalRowCyclesIso_hom_comp_iCycles_assoc]
  rw [totalRowMap_f φ p q (p + q) rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Linear.units_smul_comp,
    Linear.comp_units_smul, Category.id_comp, Category.comp_id]

/-- A bicomplex morphism preserves the actual total-row opcycle coordinates.
The proof cancels the original epic opcycle projection and keeps the same
signed-row unit on both sides. -/
@[reassoc]
theorem totalRowOpcyclesIso_hom_naturality (p q : ℕ) :
    HomologicalComplex.opcyclesMap (totalRowMap φ p) (p + q) ≫
        (L.totalRowOpcyclesIso p q).hom =
      (K.totalRowOpcyclesIso p q).hom ≫ HomologicalComplex.opcyclesMap (φ.f p) q := by
  apply (cancel_epi ((K.totalRow p).pOpcycles (p + q))).1
  simp only [Category.assoc, HomologicalComplex.p_opcyclesMap_assoc,
    L.pOpcycles_comp_totalRowOpcyclesIso_hom,
    K.pOpcycles_comp_totalRowOpcyclesIso_hom_assoc,
    HomologicalComplex.p_opcyclesMap]
  rw [totalRowMap_f φ p q (p + q) rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Linear.units_smul_comp,
    Linear.comp_units_smul, Category.id_comp, Category.comp_id]

/-- The existing native total-row homology comparison is natural in every
bicomplex morphism. Its forward square is earned from actual cycle maps
and the original homology projections, with no comparison-hypothesis input. -/
@[reassoc]
theorem totalRowHomologyIso_hom_naturality (p q : ℕ) :
    HomologicalComplex.homologyMap (totalRowMap φ p) (p + q) ≫
        (L.totalRowHomologyIso p q).hom =
      (K.totalRowHomologyIso p q).hom ≫ HomologicalComplex.homologyMap (φ.f p) q := by
  apply (cancel_epi ((K.totalRow p).homologyπ (p + q))).1
  simp only [Category.assoc, HomologicalComplex.homologyπ_naturality_assoc,
    L.totalRow_homologyπ_comp_totalRowHomologyIso_hom,
    K.totalRow_homologyπ_comp_totalRowHomologyIso_hom_assoc,
    HomologicalComplex.homologyπ_naturality]
  simpa only [Category.assoc] using
    totalRowCyclesIso_hom_naturality φ p q =≫ (L.X p).homologyπ q

/-- The inverse row-homology coordinate is natural through the same original
maps. This is the inverse form of the earned forward square. -/
@[reassoc]
theorem totalRowHomologyIso_inv_naturality (p q : ℕ) :
    (K.totalRowHomologyIso p q).inv ≫
        HomologicalComplex.homologyMap (totalRowMap φ p) (p + q) =
      HomologicalComplex.homologyMap (φ.f p) q ≫ (L.totalRowHomologyIso p q).inv := by
  have h := ((K.totalRowHomologyIso p q).inv ≫=
    totalRowHomologyIso_hom_naturality φ p q) =≫ (L.totalRowHomologyIso p q).inv
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using h

end HomologicalComplex₂
