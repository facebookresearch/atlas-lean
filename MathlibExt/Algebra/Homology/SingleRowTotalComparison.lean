/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# The native total of the original single row

The native single-complex functor in resolution degree zero gives
a bicomplex. Its actual total is isomorphic to the original complex
by the original total summand and coproduct projection. Tensor signs
give horizontal sign one, and every vertical differential is zero.
The inverse chain-map law follows from native component isomorphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v w

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
    {I : Type w} [AddMonoid I] [DecidableEq I]
    (c : ComplexShape I) [c.TensorSigns] (A : HomologicalComplex C c)

/-- The original complex as the native resolution-degree-zero row. -/
abbrev singleRow : HomologicalComplex₂ C c c :=
  ((HomologicalComplex.single (HomologicalComplex C c) c 0).obj A).flip

private def singleRowSummandProjection (p q n : I) (h : p + q = n) :
    ((singleRow c A).X p).X q ⟶ A.X n :=
  if hq : q = 0 then
    ((HomologicalComplex.eval C c p).mapIso
      (HomologicalComplex.singleObjXIsoOfEq c 0 A q hq)).hom ≫
      (A.XIsoOfEq (by simpa only [hq, add_zero] using h)).hom
  else 0

private theorem singleRowSummandProjection_self (n : I) :
    singleRowSummandProjection c A n 0 n (add_zero n) =
      (HomologicalComplex.singleObjXSelf c 0 A).hom.f n := by
  dsimp only [singleRowSummandProjection]
  rw [dif_pos rfl]
  change (HomologicalComplex.singleObjXSelf c 0 A).hom.f n ≫
      (A.XIsoOfEq (rfl : n = n)).hom = _
  rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]

private theorem isZero_singleRow_X (p q : I) (hq : q ≠ 0) :
    IsZero (((singleRow c A).X p).X q) :=
  (HomologicalComplex.eval C c p).map_isZero
    (HomologicalComplex.isZero_single_obj_X c 0 A q hq)

private def singleRowCofan (n : I) :
    GradedObject.CofanMapObjFun (singleRow c A).toGradedObject (ComplexShape.π c c c) n :=
  Cofan.mk (A.X n) (fun ⟨⟨p, q⟩, h⟩ => singleRowSummandProjection c A p q n h)

private def singleRowCofanIsColimit (n : I) : IsColimit (singleRowCofan c A n) := by
  refine Cofan.IsColimit.mk _
    (fun t => (HomologicalComplex.singleObjXSelf c 0 A).inv.f n ≫
      t.inj ⟨(n, 0), add_zero n⟩) ?_ ?_
  · intro t ⟨⟨p, q⟩, h⟩
    by_cases hq : q = 0
    · subst q
      have hp : p = n := by simpa only [ComplexShape.π, add_zero] using h
      subst p
      have he : (HomologicalComplex.singleObjXSelf c 0 A).hom.f n ≫
          (HomologicalComplex.singleObjXSelf c 0 A).inv.f n =
        𝟙 (((singleRow c A).X n).X 0) := by
        simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
          congrArg (fun f => f.f n) (HomologicalComplex.singleObjXSelf c 0 A).hom_inv_id
      change singleRowSummandProjection c A n 0 n (add_zero n) ≫
          ((HomologicalComplex.singleObjXSelf c 0 A).inv.f n ≫
            t.inj ⟨(n, 0), add_zero n⟩) = t.inj ⟨(n, 0), add_zero n⟩
      rw [singleRowSummandProjection_self, ← Category.assoc, he, Category.id_comp]
    · exact (isZero_singleRow_X c A p q hq).eq_of_src _ _
  · intro t m hm
    change m = (HomologicalComplex.singleObjXSelf c 0 A).inv.f n ≫
      t.inj ⟨(n, 0), add_zero n⟩
    apply (cancel_epi ((HomologicalComplex.eval C c n).mapIso
      (HomologicalComplex.singleObjXSelf c 0 A)).hom).mp
    have h := hm ⟨(n, 0), add_zero n⟩
    change singleRowSummandProjection c A n 0 n (add_zero n) ≫ m =
      t.inj ⟨(n, 0), add_zero n⟩ at h
    rw [singleRowSummandProjection_self] at h
    have he : (HomologicalComplex.singleObjXSelf c 0 A).hom.f n ≫
        (HomologicalComplex.singleObjXSelf c 0 A).inv.f n =
      𝟙 (((singleRow c A).X n).X 0) := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
        congrArg (fun f => f.f n) (HomologicalComplex.singleObjXSelf c 0 A).hom_inv_id
    change (HomologicalComplex.singleObjXSelf c 0 A).hom.f n ≫ m =
      (HomologicalComplex.singleObjXSelf c 0 A).hom.f n ≫
        ((HomologicalComplex.singleObjXSelf c 0 A).inv.f n ≫
          t.inj ⟨(n, 0), add_zero n⟩)
    calc
      _ = t.inj ⟨(n, 0), add_zero n⟩ := h
      _ = _ := by rw [← Category.assoc, he, Category.id_comp]

/-- The original single row has its native total without any ambient coproduct hypothesis. -/
def singleRowHasTotal : (singleRow c A).HasTotal c :=
  GradedObject.CofanMapObjFun.hasMap (singleRow c A).toGradedObject
    (ComplexShape.π c c c) (singleRowCofan c A) (singleRowCofanIsColimit c A)

variable [(singleRow c A).HasTotal c]

/-- The actual coproduct projection from the original single-row total. -/
def singleRowTotalProjectionX (n : I) :
    ((singleRow c A).total c).X n ⟶ A.X n :=
  (singleRow c A).totalDesc (fun p q h => singleRowSummandProjection c A p q n h)

/-- The degree-zero original summand has the native single-row identity reader. -/
@[reassoc]
theorem ι_singleRowTotalProjectionX (n : I) :
    (singleRow c A).ιTotal c n 0 n (add_zero n) ≫ singleRowTotalProjectionX c A n =
      (HomologicalComplex.singleObjXSelf c 0 A).hom.f n := by
  dsimp only [singleRowTotalProjectionX]
  rw [ι_totalDesc]
  exact singleRowSummandProjection_self c A n

/-- Inclusion of the original row is a chain map for the native tensor signs. -/
def singleRowTotalInclusion : A ⟶ (singleRow c A).total c where
  f n := (HomologicalComplex.singleObjXSelf c 0 A).inv.f n ≫
    (singleRow c A).ιTotal c n 0 n (add_zero n)
  comm' i j hij := by
    let S := singleRow c A
    let e := HomologicalComplex.singleObjXSelf c 0 A
    have hd₁ : S.d₁ c i 0 j =
        (S.d i j).f 0 ≫ S.ιTotal c j 0 j (add_zero j) := by
      simpa only [one_smul] using S.d₁_eq c hij 0 j (add_zero j)
    have hd₂ : S.d₂ c i 0 j = 0 := by
      change c.ε i • ((0 : (S.X i).X 0 ⟶ (S.X i).X (c.next 0)) ≫
        S.ιTotalOrZero c i (c.next 0) j) = 0
      rw [zero_comp, smul_zero]
    change (e.inv.f i ≫ S.ιTotal c i 0 i (add_zero i)) ≫
        (S.D₁ c i j + S.D₂ c i j) =
      A.d i j ≫ e.inv.f j ≫ S.ιTotal c j 0 j (add_zero j)
    simp only [Category.assoc]
    calc
      _ = e.inv.f i ≫ (S.d₁ c i 0 j + S.d₂ c i 0 j) := by
        rw [Preadditive.comp_add, ι_D₁, ι_D₂]
      _ = e.inv.f i ≫ (S.d i j).f 0 ≫ S.ιTotal c j 0 j (add_zero j) := by
        rw [hd₁, hd₂, add_zero]
      _ = A.d i j ≫ e.inv.f j ≫ S.ιTotal c j 0 j (add_zero j) := by
        rw [← Category.assoc, e.inv.comm i j, Category.assoc]

/-- The inclusion followed by the actual coproduct projection is the original identity. -/
theorem singleRowTotalInclusion_comp_projection (n : I) :
    (singleRowTotalInclusion c A).f n ≫ singleRowTotalProjectionX c A n = 𝟙 (A.X n) := by
  change ((HomologicalComplex.singleObjXSelf c 0 A).inv.f n ≫
      (singleRow c A).ιTotal c n 0 n (add_zero n)) ≫
        singleRowTotalProjectionX c A n = _
  rw [Category.assoc, ι_singleRowTotalProjectionX]
  simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
    congrArg (fun f => f.f n) (HomologicalComplex.singleObjXSelf c 0 A).inv_hom_id

/-- The projection followed by inclusion fixes every original total summand. -/
theorem singleRowTotalProjection_comp_inclusion (n : I) :
    singleRowTotalProjectionX c A n ≫ (singleRowTotalInclusion c A).f n =
      𝟙 (((singleRow c A).total c).X n) := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  by_cases hq : q = 0
  · subst q
    have hp : p = n := by simpa only [ComplexShape.π, add_zero] using h
    subst p
    have he : (HomologicalComplex.singleObjXSelf c 0 A).hom.f n ≫
        (HomologicalComplex.singleObjXSelf c 0 A).inv.f n =
      𝟙 (((singleRow c A).X n).X 0) := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
        congrArg (fun f => f.f n) (HomologicalComplex.singleObjXSelf c 0 A).hom_inv_id
    change (singleRow c A).ιTotal c n 0 n (add_zero n) ≫
        (singleRowTotalProjectionX c A n ≫
          ((HomologicalComplex.singleObjXSelf c 0 A).inv.f n ≫
            (singleRow c A).ιTotal c n 0 n (add_zero n))) =
      (singleRow c A).ιTotal c n 0 n (add_zero n) ≫ 𝟙 _
    calc
      _ = (HomologicalComplex.singleObjXSelf c 0 A).hom.f n ≫
          (HomologicalComplex.singleObjXSelf c 0 A).inv.f n ≫
            (singleRow c A).ιTotal c n 0 n (add_zero n) := by
        rw [← Category.assoc, ι_singleRowTotalProjectionX]
      _ = (singleRow c A).ιTotal c n 0 n (add_zero n) := by
        rw [← Category.assoc, he, Category.id_comp]
      _ = (singleRow c A).ιTotal c n 0 n (add_zero n) ≫ 𝟙 _ := by
        rw [Category.comp_id]
  · exact (isZero_singleRow_X c A p q hq).eq_of_src _ _

/-- Native component isomorphisms identify the actual single-row total with the original complex. -/
def singleRowTotalIso : (singleRow c A).total c ≅ A :=
  (HomologicalComplex.Hom.isoOfComponents (fun n =>
    { hom := (singleRowTotalInclusion c A).f n
      inv := singleRowTotalProjectionX c A n
      hom_inv_id := singleRowTotalInclusion_comp_projection c A n
      inv_hom_id := singleRowTotalProjection_comp_inclusion c A n })
    (fun i j h => (singleRowTotalInclusion c A).comm' i j h)).symm

/-- The inverse is the original native total summand inclusion. -/
theorem singleRowTotalIso_inv_f (n : I) :
    (singleRowTotalIso c A).inv.f n =
      (HomologicalComplex.singleObjXSelf c 0 A).inv.f n ≫
        (singleRow c A).ιTotal c n 0 n (add_zero n) := rfl

/-- The forward comparison retains the original resolution-degree-zero summand reader. -/
@[reassoc]
theorem ι_singleRowTotalIso_hom (n : I) :
    (singleRow c A).ιTotal c n 0 n (add_zero n) ≫ (singleRowTotalIso c A).hom.f n =
      (HomologicalComplex.singleObjXSelf c 0 A).hom.f n :=
  ι_singleRowTotalProjectionX c A n

end HomologicalComplex₂
