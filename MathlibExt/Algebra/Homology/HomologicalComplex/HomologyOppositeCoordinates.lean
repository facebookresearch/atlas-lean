/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Opposite

/-!
# Homology quotient and inclusion under complex opposites

The native homology-opposite isomorphism identifies the opposite
homology quotient with the original homology inclusion. These equations
retain the native cycles and opcycles comparison maps. The unopposite
homology isomorphism is natural in the original complex map.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uC vC w

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]

/-- The native homology-opposite isomorphism turns the opposite
homology quotient into the original homology inclusion. -/
@[reassoc]
theorem homologyOpIso_π (S : ShortComplex C) [S.HasHomology] :
    S.op.homologyπ ≫ S.homologyOpIso.hom =
      S.cyclesOpIso.hom ≫ S.homologyι.op := by
  have h := S.rightHomologyData.op.leftHomologyπ_comp_leftHomologyIso_hom
  change S.op.leftHomologyπ ≫ S.leftHomologyOpIso.hom =
    S.cyclesOpIso.hom ≫ S.rightHomologyι.op at h
  calc
    _ = (S.op.homologyπ ≫ S.op.leftHomologyIso.inv) ≫
        S.leftHomologyOpIso.hom ≫ S.rightHomologyIso.inv.op := by
      change S.op.homologyπ ≫ S.op.leftHomologyIso.inv ≫
        S.leftHomologyOpIso.hom ≫ S.rightHomologyIso.inv.op = _
      simp only [Category.assoc]
    _ = S.op.leftHomologyπ ≫ S.leftHomologyOpIso.hom ≫
        S.rightHomologyIso.inv.op := by
      rw [S.op.homologyπ_comp_leftHomologyIso_inv]
    _ = S.cyclesOpIso.hom ≫ S.rightHomologyι.op ≫
        S.rightHomologyIso.inv.op := by
      rw [← Category.assoc, h, Category.assoc]
    _ = _ := by
      change S.cyclesOpIso.hom ≫ S.rightHomologyι.op ≫
        S.rightHomologyIso.inv.op =
          S.cyclesOpIso.hom ≫ (S.rightHomologyIso.inv ≫ S.rightHomologyι).op
      rw [op_comp]

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {I : Type w} {c : ComplexShape I}

/-- The inverse native cycles-opposite chart retains the original
opcycle projection as the opposite cycle inclusion. -/
@[reassoc]
theorem cyclesOpIso_inv_iCycles (K : HomologicalComplex C c) (i : I) [K.HasHomology i] :
    (K.cyclesOpIso i).inv ≫ K.op.iCycles i = (K.pOpcycles i).op :=
  (K.sc i).cyclesOpIso_inv_op_iCycles

/-- The native cycles-opposite chart carries the original opposite
opcycle projection to the actual opposite cycle inclusion. -/
@[reassoc]
theorem cyclesOpIso_hom_pOpcycles (K : HomologicalComplex C c) (i : I) [K.HasHomology i] :
    (K.cyclesOpIso i).hom ≫ (K.pOpcycles i).op = K.op.iCycles i := by
  rw [← cyclesOpIso_inv_iCycles, Iso.hom_inv_id_assoc]

/-- The native homology-opposite isomorphism identifies the actual
opposite homology quotient with the original homology inclusion. -/
@[reassoc]
theorem homologyOp_homologyπ (K : HomologicalComplex C c) (i : I) [K.HasHomology i] :
    K.op.homologyπ i ≫ (K.homologyOp i).hom =
      (K.cyclesOpIso i).hom ≫ (K.homologyι i).op :=
  (K.sc i).homologyOpIso_π

/-- The inverse comparison expresses the opposite homology quotient
through the original homology inclusion and native inverse charts. -/
@[reassoc]
theorem cyclesOpIso_inv_homologyπ (K : HomologicalComplex C c) (i : I) [K.HasHomology i] :
    (K.cyclesOpIso i).inv ≫ K.op.homologyπ i =
      (K.homologyι i).op ≫ (K.homologyOp i).inv := by
  apply (cancel_mono (K.homologyOp i).hom).1
  rw [Category.assoc, homologyOp_homologyπ, Iso.inv_hom_id_assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The native unopposite homology isomorphism commutes with the actual
unopposite complex map and the original unopposite homology map. -/
@[reassoc]
theorem homologyUnop_hom_naturality {K L : HomologicalComplex Cᵒᵖ c}
    (f : K ⟶ L) (i : I) [K.HasHomology i] [L.HasHomology i] :
    homologyMap ((unopFunctor C c).map f.op) i ≫ (K.homologyUnop i).hom =
      (L.homologyUnop i).hom ≫ (homologyMap f i).unop := by
  apply Quiver.Hom.op_inj
  change (K.unop.homologyOp i).hom ≫
      (homologyMap ((unopFunctor C c).map f.op) i).op =
    homologyMap f i ≫ (L.unop.homologyOp i).hom
  exact (homologyOp_hom_naturality ((unopFunctor C c).map f.op) i).symm

/-- The actual unopposite homology functor is naturally the unopposite
of original homology, through the native component isomorphisms. -/
def homologyUnopNatIso [CategoryWithHomology C] (i : I) :
    unopFunctor C c ⋙ homologyFunctor C c.symm i ≅ (homologyFunctor Cᵒᵖ c i).leftOp :=
  NatIso.ofComponents (fun K => (unop K).homologyUnop i)
    (fun f => homologyUnop_hom_naturality f.unop i)

end HomologicalComplex
