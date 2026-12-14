/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalSignedRowHomology
public import MathlibExt.Algebra.Homology.PartialTotalHorizontalRowCocycle
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Cycle coordinates of the canonical signed total rows

The native extension comparison and the existing signed-row isomorphism
identify cycles of the row placed in total degree `p + q` with cycles in
the original row degree `q`. The comparison retains the original cycle
inclusion and homology projection, including the actual factor `ε(p)^q`.

These equations use the existing `totalRowHomologyIso` and its original
native extension coordinates. No homology comparison is an input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [CategoryWithHomology C]

/-- For a shifted morphism of integer cochain complexes, the original cycle
projection and homology inclusion read the induced homology map as the actual
component followed by its native shift coordinate and opcycle projection. -/
@[reassoc]
theorem homologyπ_shiftMap_homologyι
    {K L : CochainComplex C ℤ} {n : ℤ} (f : K ⟶ L⟦n⟧)
    (a a' : ℤ) (ha' : n + a = a') :
    K.homologyπ a ≫
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
          f a a' ha' ≫ L.homologyι a' =
      K.iCycles a ≫ f.f a ≫ (L.shiftFunctorObjXIso n a a' (by omega)).hom ≫
        L.pOpcycles a' := by
  let α := (HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) a).map f
  let β := (CochainComplex.shiftShortComplexFunctorIso C n a a' ha').hom.app L
  simp only [Functor.shiftMap, Functor.shiftIso, Functor.ShiftSequence.shiftIso,
    CochainComplex.ShiftSequence.shiftIso_hom_app, Category.assoc]
  change (K.sc a).homologyπ ≫
      CategoryTheory.ShortComplex.homologyMap α ≫
        CategoryTheory.ShortComplex.homologyMap β ≫ (L.sc a').homologyι = _
  rw [← CategoryTheory.ShortComplex.homologyMap_comp]
  simpa only [CategoryTheory.ShortComplex.homologyπ_naturality_assoc,
    CategoryTheory.ShortComplex.homology_π_ι,
    CategoryTheory.ShortComplex.cyclesMap_i_assoc, α, β,
    CategoryTheory.ShortComplex.comp_τ₂, Category.assoc,
    CochainComplex.shiftShortComplexFunctorIso_hom_app_τ₂]

end CochainComplex

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (B : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- For an abelian category and a nonnegative bicomplex, cycles of its signed
`p`th total row in degree `p + q` are cycles of the original row in degree `q`.
The comparison is the native extension map followed by `signedRowIso`. -/
noncomputable def totalRowCyclesIso (p q : ℕ) :
    (B.totalRow p).cycles (p + q) ≅ (B.X p).cycles q :=
  (B.signedRow p).extendCyclesIso (ComplexShape.embeddingDown'Add 1 p) (by
    change q + p = p + q
    omega) ≪≫ HomologicalComplex.cyclesMapIso (B.signedRowIso p) q

/-- The original homology projection followed by the existing total-row homology
comparison equals the actual cycle comparison followed by the original row's
homology projection. -/
@[reassoc]
theorem totalRow_homologyπ_comp_totalRowHomologyIso_hom (p q : ℕ) :
    (B.totalRow p).homologyπ (p + q) ≫ (B.totalRowHomologyIso p q).hom =
      (B.totalRowCyclesIso p q).hom ≫ (B.X p).homologyπ q := by
  let e := ComplexShape.embeddingDown'Add 1 p
  have h : e.f q = p + q := by
    change q + p = p + q
    omega
  dsimp only [totalRowHomologyIso, totalRowCyclesIso]
  simp only [Category.assoc]
  change ((B.signedRow p).extend e).homologyπ (p + q) ≫
      ((B.signedRow p).extendHomologyIso e h).hom ≫
        HomologicalComplex.homologyMap (B.signedRowIso p).hom q =
    ((B.signedRow p).extendCyclesIso e h).hom ≫
      HomologicalComplex.cyclesMap (B.signedRowIso p).hom q ≫
        (B.X p).homologyπ q
  simp only [HomologicalComplex.homologyπ_extendHomologyIso_hom_assoc,
    HomologicalComplex.homologyπ_naturality]

/-- In original object coordinates, the cycle comparison is the native total-row
coordinate followed by multiplication with the actual signed-row factor `ε(p)^q`.
This equation retains the original cycle inclusions on both sides. -/
@[reassoc]
theorem totalRowCyclesIso_hom_comp_iCycles (p q : ℕ) :
    (B.totalRowCyclesIso p q).hom ≫ (B.X p).iCycles q =
      (B.totalRow p).iCycles (p + q) ≫
        (B.totalRowXIso p q (p + q) rfl).hom ≫
          (((ComplexShape.down ℕ).ε p) ^ q • 𝟙 ((B.X p).X q)) := by
  let e := ComplexShape.embeddingDown'Add 1 p
  have h : e.f q = p + q := by
    change q + p = p + q
    omega
  dsimp only [totalRowCyclesIso]
  simp only [Category.assoc]
  change ((B.signedRow p).extendCyclesIso e h).hom ≫
      HomologicalComplex.cyclesMap (B.signedRowIso p).hom q ≫
        (B.X p).iCycles q =
    ((B.signedRow p).extend e).iCycles (p + q) ≫
      ((B.signedRow p).extendXIso e h).hom ≫
        (((ComplexShape.down ℕ).ε p) ^ q • 𝟙 ((B.X p).X q))
  rw [HomologicalComplex.cyclesMap_i]
  rw [← Category.assoc, HomologicalComplex.extendCyclesIso_hom_iCycles]
  simp only [Category.assoc, B.signedRowIso_hom_f]

/-- Opcycles of the signed total row in degree `p + q` are opcycles of the
original row in degree `q`, using the same native extension and signed-row data. -/
noncomputable def totalRowOpcyclesIso (p q : ℕ) :
    (B.totalRow p).opcycles (p + q) ≅ (B.X p).opcycles q :=
  (B.signedRow p).extendOpcyclesIso (ComplexShape.embeddingDown'Add 1 p) (by
    change q + p = p + q
    omega) ≪≫ HomologicalComplex.opcyclesMapIso (B.signedRowIso p) q

/-- The native total-row homology comparison retains the original homology
inclusion through the actual opcycle comparison. -/
@[reassoc]
theorem totalRowHomologyIso_hom_comp_homologyι (p q : ℕ) :
    (B.totalRowHomologyIso p q).hom ≫ (B.X p).homologyι q =
      (B.totalRow p).homologyι (p + q) ≫ (B.totalRowOpcyclesIso p q).hom := by
  dsimp only [totalRowHomologyIso, totalRowOpcyclesIso]
  simp only [Category.assoc, HomologicalComplex.homologyι_naturality,
    HomologicalComplex.extendHomologyIso_hom_homologyι_assoc]

/-- In original row coordinates, the native opcycle comparison reads the
opcycle projection with the actual signed-row factor `ε(p)^q`. -/
@[reassoc]
theorem pOpcycles_comp_totalRowOpcyclesIso_hom (p q : ℕ) :
    (B.totalRow p).pOpcycles (p + q) ≫ (B.totalRowOpcyclesIso p q).hom =
      (B.totalRowXIso p q (p + q) rfl).hom ≫
        (((ComplexShape.down ℕ).ε p) ^ q • 𝟙 ((B.X p).X q)) ≫ (B.X p).pOpcycles q := by
  dsimp only [totalRowOpcyclesIso]
  simp only [Category.assoc, HomologicalComplex.pOpcycles_extendOpcyclesIso_hom_assoc,
    HomologicalComplex.p_opcyclesMap, B.signedRowIso_hom_f]

/-- The actual shifted horizontal row morphism, read between native extension
homology coordinates, has the original component `partialTotalHorizontalRowF`
between the cycle inclusion and opcycle projection. This holds in every total
degree, including degrees outside the row support. -/
@[reassoc]
theorem partialTotalHorizontalRowShift_homologyπ_homologyι (p n : ℕ) :
    (B.totalRow (p + 1)).homologyπ (n + 1) ≫
      ((B.totalRow (p + 1)).extendHomologyIso ComplexShape.embeddingDownNat rfl).inv ≫
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
        (B.partialTotalHorizontalRowShift p)
        (ComplexShape.embeddingDownNat.f (n + 1))
        (ComplexShape.embeddingDownNat.f n) (by
          simp only [ComplexShape.embeddingDownNat_f, Nat.cast_add, Nat.cast_one]
          omega) ≫
      ((B.totalRow p).extendHomologyIso ComplexShape.embeddingDownNat rfl).hom ≫
      (B.totalRow p).homologyι n =
    (B.totalRow (p + 1)).iCycles (n + 1) ≫ B.partialTotalHorizontalRowF p n ≫
      (B.totalRow p).pOpcycles n := by
  let e := ComplexShape.embeddingDownNat
  let eS := (B.totalRow (p + 1)).extendXIso e (i := n + 1) rfl
  let eT := (B.totalRow p).extendXIso e (i := n) rfl
  let s := CochainComplex.shiftFunctorObjXIso ((B.totalRow p).extend e)
    1 (e.f (n + 1)) (e.f n) (by
      simp only [e, ComplexShape.embeddingDownNat_f, Nat.cast_add, Nat.cast_one]
      omega)
  have hread : eS.inv ≫ (B.partialTotalHorizontalRowShift p).f (e.f (n + 1)) ≫
      s.hom ≫ eT.hom = B.partialTotalHorizontalRowF p n := by
    have h := (eS.inv ≫= B.partialTotalHorizontalRowShift_f_comp_shiftIso p n) =≫ eT.hom
    simpa only [eS, eT, s, e, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id] using h
  simp only [Category.assoc, HomologicalComplex.homologyπ_extendHomologyIso_inv_assoc,
    HomologicalComplex.extendHomologyIso_hom_homologyι]
  rw [CochainComplex.homologyπ_shiftMap_homologyι_assoc]
  rw [HomologicalComplex.extendCyclesIso_inv_iCycles_assoc,
    HomologicalComplex.pOpcycles_extendOpcyclesIso_hom]
  change (B.totalRow (p + 1)).iCycles (n + 1) ≫ eS.inv ≫
    (B.partialTotalHorizontalRowShift p).f (e.f (n + 1)) ≫ s.hom ≫
      eT.hom ≫ (B.totalRow p).pOpcycles n = _
  calc
    _ = (B.totalRow (p + 1)).iCycles (n + 1) ≫
        (eS.inv ≫ (B.partialTotalHorizontalRowShift p).f (e.f (n + 1)) ≫
          s.hom ≫ eT.hom) ≫ (B.totalRow p).pOpcycles n := by simp only [Category.assoc]
    _ = _ := by rw [hread]

/-- The existing horizontal-row homology map retains its original total-row
cycle and opcycle readout. The source total degree is `p + 1 + q`, and the
target total degree is `p + q`. -/
@[reassoc]
theorem partialTotalHorizontalRowHomology_homologyπ_homologyι (p q : ℕ) :
    (B.totalRow (p + 1)).homologyπ (p + 1 + q) ≫
        B.partialTotalHorizontalRowHomology p q ≫ (B.totalRow p).homologyι (p + q) =
      (B.totalRow (p + 1)).iCycles (p + 1 + q) ≫
        ((B.totalRow (p + 1)).XIsoOfEq (show p + 1 + q = p + q + 1 by omega)).hom ≫
        B.partialTotalHorizontalRowF p (p + q) ≫ (B.totalRow p).pOpcycles (p + q) := by
  simpa only [partialTotalHorizontalRowHomology, ComplexShape.embeddingDownNat_f,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
    HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp] using
    B.partialTotalHorizontalRowShift_homologyπ_homologyι p (p + q)

@[reassoc]
private theorem totalRowXIso_index_eq
    (p q n n' : ℕ) (h : p + q = n) (h' : p + q = n') (hn : n = n') :
    ((B.totalRow p).XIsoOfEq hn).hom ≫ (B.totalRowXIso p q n' h').hom =
      (B.totalRowXIso p q n h).hom := by
  subst n'
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]

/-- The actual horizontal-row homology map is the original horizontal
homology map in signed-row coordinates. The coefficient is the ratio of
the two actual signed-row factors, and no transport square is a premise. -/
@[reassoc]
theorem partialTotalHorizontalRowHomology_comp_totalRowHomologyIso_hom (p q : ℕ) :
    B.partialTotalHorizontalRowHomology p q ≫ (B.totalRowHomologyIso p q).hom =
      (B.totalRowHomologyIso (p + 1) q).hom ≫
        ((((ComplexShape.down ℕ).ε p) ^ q *
          (((ComplexShape.down ℕ).ε (p + 1)) ^ q)⁻¹) •
            HomologicalComplex.homologyMap (B.d (p + 1) p) q) := by
  apply (cancel_epi ((B.totalRow (p + 1)).homologyπ (p + 1 + q))).1
  apply (cancel_mono ((B.X p).homologyι q)).1
  simp only [Category.assoc, Linear.comp_units_smul, Linear.units_smul_comp]
  rw [B.totalRowHomologyIso_hom_comp_homologyι,
    B.partialTotalHorizontalRowHomology_homologyπ_homologyι_assoc,
    B.pOpcycles_comp_totalRowOpcyclesIso_hom]
  rw [B.totalRow_homologyπ_comp_totalRowHomologyIso_hom_assoc,
    HomologicalComplex.homologyι_naturality,
    HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.p_opcyclesMap,
    B.totalRowCyclesIso_hom_comp_iCycles_assoc]
  rw [B.partialTotalHorizontalRowF_eq p q]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [B.totalRowXIso_index_eq_assoc (p + 1) q (p + 1 + q) (p + q + 1)
    rfl (by omega) (by omega)]
  simp only [Category.assoc, Linear.units_smul_comp, Linear.comp_units_smul,
    Category.id_comp, Category.comp_id, smul_smul, mul_assoc, inv_mul_cancel, mul_one]

end HomologicalComplex₂
