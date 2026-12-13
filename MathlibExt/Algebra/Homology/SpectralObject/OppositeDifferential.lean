/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.OppositeProjection
public import MathlibExt.Algebra.Homology.SpectralObject.OppositeE
public import Mathlib.CategoryTheory.EqToHom

/-!
# Opposite projections of interval homology

The opposite original defining short complex compares its cycles and
opcycles with the reversed spectral-object cycles and opcycles. Its homology
projection and inclusion are the opposite original inclusion and projection.
These are the endpoint identities for opposite spectral-object differentials.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe uC vC uI

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} [Preorder I]
  {i₀ i₁ i₂ i₃ : I} (f₁ : i₀ ⟶ i₁) (f₂ : i₁ ⟶ i₂) (f₃ : i₂ ⟶ i₃)
  (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂)

/-- A reversed interval in degree `-n` is the opposite original interval
in degree `n`, through its computed index and degree equality. -/
def opIntervalIso (X : SpectralObject C I) {i j : I} (f : i ⟶ j) (n : ℤ) :
    (X.op.H (-n)).obj (mk₁ ((orderDualEquivalence I).inverse.map f.op)) ≅
      Opposite.op ((X.H n).obj (mk₁ f)) := by
  have hf : ((orderDualEquivalence I).functor.map
      ((orderDualEquivalence I).inverse.map f.op)).unop = f := Subsingleton.elim _ _
  apply eqToIso
  rw [op_H_obj, neg_neg, hf]

/-- The interval chart is the middle-object chart of the same original
defining short-complex comparison. -/
theorem opIntervalIso_eq_mid (X : SpectralObject C I) :
    (ShortComplex.π₂ : ShortComplex Cᵒᵖ ⥤ Cᵒᵖ).mapIso
        (opShortComplexIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X) =
      opIntervalIso X f₂ n₁ := by
  unfold opShortComplexIso opIntervalIso
  rw [eqToIso_map]

/-- The interval chart commutes with the original interval map, with its
two endpoints reversed by the order-dual index equivalence. -/
@[reassoc]
theorem opIntervalIso_naturality (X : SpectralObject C I)
    {i j i' j' : I} (f : i ⟶ j) (g : i' ⟶ j') (α : mk₁ f ⟶ mk₁ g) (n : ℤ) :
    (X.op.H (-n)).map
        (homMk₁ ((orderDualEquivalence I).inverse.map (α.app 1).op)
          ((orderDualEquivalence I).inverse.map (α.app 0).op) (Subsingleton.elim _ _)) ≫
          (opIntervalIso X f n).hom =
      (opIntervalIso X g n).hom ≫ ((X.H n).map α).op := by
  let β : mk₁ ((orderDualEquivalence I).inverse.map g.op) ⟶
      mk₁ ((orderDualEquivalence I).inverse.map f.op) :=
    homMk₁ ((orderDualEquivalence I).inverse.map (α.app 1).op)
      ((orderDualEquivalence I).inverse.map (α.app 0).op) (Subsingleton.elim _ _)
  have hb : ((reverseIntervalFunctor I).map β).unop = α := by
    apply NatTrans.ext
    funext k
    exact Subsingleton.elim _ _
  have hf : ((orderDualEquivalence I).functor.map
      ((orderDualEquivalence I).inverse.map f.op)).unop = f := Subsingleton.elim _ _
  have hg : ((orderDualEquivalence I).functor.map
      ((orderDualEquivalence I).inverse.map g.op)).unop = g := Subsingleton.elim _ _
  simpa only [opIntervalIso, SpectralObject.op, neg_neg, hf, hg, β, hb,
    Functor.comp_map, Functor.op_map, eqToIso_refl, Iso.refl_hom,
    Category.comp_id, Category.id_comp]

/-- The interval charts retain the original connecting map with its
degree and interval directions reversed. -/
@[reassoc]
theorem opIntervalIso_δ (X : SpectralObject C I)
    {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (a b : ℤ) (h : a + 1 = b) :
    X.op.δ ((orderDualEquivalence I).inverse.map g.op)
        ((orderDualEquivalence I).inverse.map f.op) (-b) (-a) (by omega) ≫
          (opIntervalIso X g a).hom =
      (opIntervalIso X f b).hom ≫ (X.δ f g a b h).op := by
  have hf : ((orderDualEquivalence I).functor.map
      ((orderDualEquivalence I).inverse.map f.op)).unop = f := Subsingleton.elim _ _
  have hg : ((orderDualEquivalence I).functor.map
      ((orderDualEquivalence I).inverse.map g.op)).unop = g := Subsingleton.elim _ _
  simp only [opIntervalIso, op_δ, op_H_obj, neg_neg, hf, hg,
    eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp]

/-- The cycles of the reversed interval complex identify to the opposite
original opcycles through the native cycle and opposite-cycle comparisons. -/
def opCyclesIso (X : SpectralObject C I) :
    X.op.cycles ((orderDualEquivalence I).inverse.map f₃.op)
        ((orderDualEquivalence I).inverse.map f₂.op) (-n₁) ≅
      Opposite.op (X.opcycles f₂ f₃ n₁) :=
  (X.op.cyclesIso ((orderDualEquivalence I).inverse.map f₃.op)
      ((orderDualEquivalence I).inverse.map f₂.op)
      ((orderDualEquivalence I).inverse.map f₁.op)
      (-n₂) (-n₁) (-n₀) (by omega) (by omega)).symm ≪≫
    ShortComplex.cyclesMapIso (opShortComplexIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X) ≪≫
    (X.shortComplex f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).cyclesOpIso ≪≫
    (X.opcyclesIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).symm.op

/-- The opcycles of the reversed interval complex identify to the opposite
original cycles through the corresponding native cokernel comparisons. -/
def opOpcyclesIso (X : SpectralObject C I) :
    X.op.opcycles ((orderDualEquivalence I).inverse.map f₂.op)
        ((orderDualEquivalence I).inverse.map f₁.op) (-n₁) ≅
      Opposite.op (X.cycles f₁ f₂ n₁) :=
  (X.op.opcyclesIso ((orderDualEquivalence I).inverse.map f₃.op)
      ((orderDualEquivalence I).inverse.map f₂.op)
      ((orderDualEquivalence I).inverse.map f₁.op)
      (-n₂) (-n₁) (-n₀) (by omega) (by omega)).symm ≪≫
    ShortComplex.opcyclesMapIso (opShortComplexIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X) ≪≫
    (X.shortComplex f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).opcyclesOpIso ≪≫
    (X.cyclesIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).symm.op

/-- Under the canonical opposite interval-homology chart, the reversed
cycle projection is the opposite original homology inclusion. -/
@[reassoc]
theorem op_πE (X : SpectralObject C I) :
    X.op.πE ((orderDualEquivalence I).inverse.map f₃.op)
        ((orderDualEquivalence I).inverse.map f₂.op)
        ((orderDualEquivalence I).inverse.map f₁.op)
        (-n₂) (-n₁) (-n₀) (by omega) (by omega) ≫
          (opEIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X).hom =
      (opCyclesIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X).hom ≫
        (X.ιE f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).op := by
  let S := X.shortComplex f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂
  let e := opShortComplexIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X
  simp only [opEIso, opCyclesIso, πE, ιE, Iso.trans_hom, Iso.symm_hom,
    Iso.op_hom, Functor.mapIso_hom, Category.assoc, op_comp]
  rw [reassoc_of% (ShortComplex.homologyπ_naturality e.hom),
    S.homologyOpIso_π,
    Iso.inv_hom_id_assoc (X.opcyclesIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).op]

/-- The reversed homology inclusion is the opposite original cycle
projection under the same canonical interval-homology chart. -/
@[reassoc]
theorem op_ιE (X : SpectralObject C I) :
    (opEIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X).hom ≫
        (X.πE f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).op =
      X.op.ιE ((orderDualEquivalence I).inverse.map f₃.op)
          ((orderDualEquivalence I).inverse.map f₂.op)
          ((orderDualEquivalence I).inverse.map f₁.op)
          (-n₂) (-n₁) (-n₀) (by omega) (by omega) ≫
        (opOpcyclesIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X).hom := by
  let S := X.shortComplex f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂
  let e := opShortComplexIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X
  simp only [opEIso, opOpcyclesIso, πE, ιE, Iso.trans_hom, Iso.symm_hom,
    Iso.op_hom, Functor.mapIso_hom, Category.assoc, op_comp]
  rw [reassoc_of% S.homologyOpIso_ι,
    reassoc_of% (ShortComplex.homologyι_naturality e.hom),
    Iso.hom_inv_id_assoc (X.op.opcyclesIso
      ((orderDualEquivalence I).inverse.map f₃.op)
      ((orderDualEquivalence I).inverse.map f₂.op)
      ((orderDualEquivalence I).inverse.map f₁.op)
      (-n₂) (-n₁) (-n₀) (by omega) (by omega))]

/-- The reversed cycle inclusion is the opposite original opcycle
projection through the actual interval and cycle charts. -/
@[reassoc]
theorem opCyclesIso_i (X : SpectralObject C I) :
    (opCyclesIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X).hom ≫ (X.pOpcycles f₂ f₃ n₁).op =
      X.op.iCycles ((orderDualEquivalence I).inverse.map f₃.op)
          ((orderDualEquivalence I).inverse.map f₂.op) (-n₁) ≫
        (opIntervalIso X f₂ n₁).hom := by
  let S := X.shortComplex f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂
  let e := opShortComplexIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X
  have hp : (X.pOpcycles f₂ f₃ n₁).op =
      (X.opcyclesIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).hom.op ≫ S.pOpcycles.op := by
    simpa only [op_comp] using (congrArg Quiver.Hom.op
      (X.p_opcyclesIso_hom f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂)).symm
  have hc : S.cyclesOpIso.hom ≫ S.pOpcycles.op = S.op.iCycles := by
    rw [← S.cyclesOpIso_inv_op_iCycles, Iso.hom_inv_id_assoc]
  have hm : e.hom.τ₂ = (opIntervalIso X f₂ n₁).hom := by
    change ((ShortComplex.π₂ : ShortComplex Cᵒᵖ ⥤ Cᵒᵖ).mapIso e).hom = _
    rw [opIntervalIso_eq_mid]
  simp only [opCyclesIso, Iso.trans_hom, Iso.symm_hom, Iso.op_hom, Category.assoc]
  rw [hp, Iso.inv_hom_id_assoc (X.opcyclesIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).op,
    hc, ShortComplex.cyclesMap_i e.hom,
    ← Category.assoc, X.op.cyclesIso_inv_i, hm]

/-- The reversed opcycle projection is the opposite original cycle
inclusion through the corresponding actual interval charts. -/
@[reassoc]
theorem p_opOpcyclesIso (X : SpectralObject C I) :
    X.op.pOpcycles ((orderDualEquivalence I).inverse.map f₂.op)
        ((orderDualEquivalence I).inverse.map f₁.op) (-n₁) ≫
          (opOpcyclesIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X).hom =
      (opIntervalIso X f₂ n₁).hom ≫ (X.iCycles f₁ f₂ n₁).op := by
  let S := X.shortComplex f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂
  let e := opShortComplexIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ X
  have hi : S.iCycles.op ≫ (X.cyclesIso f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).inv.op =
      (X.iCycles f₁ f₂ n₁).op := by
    simpa only [op_comp] using congrArg Quiver.Hom.op
      (X.cyclesIso_inv_i f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂)
  have hm : e.hom.τ₂ = (opIntervalIso X f₂ n₁).hom := by
    change ((ShortComplex.π₂ : ShortComplex Cᵒᵖ ⥤ Cᵒᵖ).mapIso e).hom = _
    rw [opIntervalIso_eq_mid]
  simp only [opOpcyclesIso, Iso.trans_hom, Iso.symm_hom, Iso.op_hom, Category.assoc]
  rw [← Category.assoc, X.op.p_opcyclesIso_inv,
    reassoc_of% (ShortComplex.p_opcyclesMap e.hom),
    reassoc_of% S.op_pOpcycles_opcyclesOpIso_hom, hi, hm]

end CategoryTheory.Abelian.SpectralObject
