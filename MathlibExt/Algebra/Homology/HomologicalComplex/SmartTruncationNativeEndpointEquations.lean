/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Characteristic term equations of the native lower smart projection

The native lower projection is an extension lift of the restriction-to-truncation
map. At a boundary term, its component followed by the native opcycles chart is
the original opcycles projection. Away from the boundary but inside the embedding,
the component followed by the native term chart is the identity. These equations
use the actual native constructor; no term comparison is supplied as input.

Source: native `Embedding.liftExtend_f`, the restriction-to-truncation component
equations, and native extension/truncation term isomorphisms.
-/

@[expose] public section

universe v u uI uJ

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {I : Type uI} {J : Type uJ} {c : ComplexShape I} {c' : ComplexShape J}

/-- **Native lower boundary projection through the actual opcycles chart.**
For the stated abelian category, shapes `c,c'`, actual `K : HomologicalComplex C c'`,
native truncating embedding `e : c.Embedding c'` with `e.IsTruncGE`, an index
`i : I`, `j : J`, `hij : e.f i = j`, and actual boundary `hb : e.BoundaryGE i`,
\[
  (\pi_{K,e})_j\,(\operatorname{truncXOpcyclesIso})_j=K.pOpcycles(j).
\]

Source: the actual native extension lift component and boundary quotient component equation. -/
lemma πTruncGE_f_comp_opcyclesChart (K : HomologicalComplex C c')
    (e : c.Embedding c') [e.IsTruncGE] {i : I} {j : J}
    (hij : e.f i = j) (hb : e.BoundaryGE i) :
    (K.πTruncGE e).f j ≫ (K.truncGEXIsoOpcycles e hij hb).hom = K.pOpcycles j := by
  unfold HomologicalComplex.πTruncGE
  rw [e.liftExtend_f (K.restrictionToTruncGE' e) (K.restrictionToTruncGE'_hasLift e) hij]
  rw [K.restrictionToTruncGE'_f_eq_iso_hom_pOpcycles_iso_inv e hij hb]
  simp only [HomologicalComplex.truncGEXIsoOpcycles, Iso.trans_hom, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id]

/-- **Native lower nonboundary projection through the actual retained-term chart.**
For the same category, shapes, actual `K`, native truncating embedding `e`,
indices `i,j`, `hij : e.f i = j`, and `hb : ¬ e.BoundaryGE i`,
\[
  (\pi_{K,e})_j\,(\operatorname{truncXIso})_j=1_{K.X_j}.
\]
This is the characteristic equation at a retained original complex term.

Source: native extension-lift component and nonboundary restriction component equations. -/
lemma πTruncGE_f_comp_retainedChart (K : HomologicalComplex C c')
    (e : c.Embedding c') [e.IsTruncGE] {i : I} {j : J}
    (hij : e.f i = j) (hb : ¬ e.BoundaryGE i) :
    (K.πTruncGE e).f j ≫ (K.truncGEXIso e hij hb).hom = 𝟙 _ := by
  unfold HomologicalComplex.πTruncGE
  rw [e.liftExtend_f (K.restrictionToTruncGE' e) (K.restrictionToTruncGE'_hasLift e) hij]
  rw [K.restrictionToTruncGE'_f_eq_iso_hom_iso_inv e hij hb]
  simp only [HomologicalComplex.truncGEXIso, Iso.trans_hom, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id]

/-- **Native upper boundary inclusion through the actual cycles chart.**
For the same abelian category, shapes, actual `K`, native upper truncating
embedding `e`, indices `i,j`, `hij : e.f i = j`, and `hb : e.BoundaryLE i`,
\[
  (\iota_{K,e})_j=(\operatorname{truncXCyclesIso})_j\,K.iCycles(j).
\]
The equation is the native opposite of the actual lower projection equation.

Source: native truncation duality and the native opcycles/opposite-cycles projection identity. -/
lemma ιTruncLE_f_eq_cyclesChart_iCycles (K : HomologicalComplex C c')
    (e : c.Embedding c') [e.IsTruncLE] {i : I} {j : J}
    (hij : e.f i = j) (hb : e.BoundaryLE i) :
    (K.ιTruncLE e).f j = (K.truncLEXIsoCycles e hij hb).hom ≫ K.iCycles j := by
  let a := K.op.truncGEXIsoOpcycles e.op hij (by simpa using hb)
  let b := K.opcyclesOpIso j
  have ha : (K.op.πTruncGE e.op).f j = K.op.pOpcycles j ≫ a.inv := by
    calc
      _ = ((K.op.πTruncGE e.op).f j ≫ a.hom) ≫ a.inv := by
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = _ := congrArg (fun x ↦ x ≫ a.inv)
        (πTruncGE_f_comp_opcyclesChart K.op e.op hij (by simpa using hb))
  have hb' : K.op.pOpcycles j ≫ b.hom = (K.iCycles j).op :=
    (K.sc j).op_pOpcycles_opcyclesOpIso_hom
  have h : (K.op.πTruncGE e.op).f j = ((K.iCycles j).op ≫ b.inv) ≫ a.inv := by
    rw [ha]
    congr 1
    calc
      _ = (K.op.pOpcycles j ≫ b.hom) ≫ b.inv := by
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = _ := congrArg (fun x ↦ x ≫ b.inv) hb'
  change ((K.op.πTruncGE e.op).f j).unop = a.inv.unop ≫ b.inv.unop ≫ K.iCycles j
  simpa only [unop_comp, Quiver.Hom.unop_op, Category.assoc]
    using congrArg Quiver.Hom.unop h

/-- **Native upper retained-term inclusion is the actual retained-term chart.**
For the same category, shapes, actual `K`, upper truncating `e`, indices `i,j`,
`hij : e.f i = j`, and `hb : ¬ e.BoundaryLE i`,
\[
  (\iota_{K,e})_j=(\operatorname{truncXIso})_j.
\]

Source: the native opposite of the retained-term lower projection equation. -/
lemma ιTruncLE_f_eq_retainedChart (K : HomologicalComplex C c')
    (e : c.Embedding c') [e.IsTruncLE] {i : I} {j : J}
    (hij : e.f i = j) (hb : ¬ e.BoundaryLE i) :
    (K.ιTruncLE e).f j = (K.truncLEXIso e hij hb).hom := by
  let a := K.op.truncGEXIso e.op hij (by simpa using hb)
  have h : (K.op.πTruncGE e.op).f j = a.inv := by
    calc
      _ = ((K.op.πTruncGE e.op).f j ≫ a.hom) ≫ a.inv := by
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = _ := by
        rw [πTruncGE_f_comp_retainedChart K.op e.op hij (by simpa using hb), Category.id_comp]
  change ((K.op.πTruncGE e.op).f j).unop = a.inv.unop
  exact congrArg Quiver.Hom.unop h

end HomologicalComplex

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **Actual integer lower endpoint projection equation.**
For the stated abelian category, actual integer cochain `K`, and `n : ℤ`,
\[
  (\pi_{\ge n})_n\,(K.truncGEXIsoOpcycles(n))=K.pOpcycles(n).
\]

Source: the native boundary equation at index `0` of `embeddingUpIntGE n`. -/
lemma πTruncGE_endpoint_comp_opcyclesChart (K : CochainComplex C ℤ) (n : ℤ) :
    (K.πTruncGE n).f n ≫ (K.truncGEXIsoOpcycles n).hom = K.pOpcycles n := by
  exact HomologicalComplex.πTruncGE_f_comp_opcyclesChart K (embeddingUpIntGE n)
    (i := 0) (by simp) (by rw [boundaryGE_embeddingUpIntGE_iff])

/-- **Actual integer upper endpoint inclusion equation.**
For the stated abelian category, actual integer cochain `K`, and `n : ℤ`,
\[
  (\iota_{\le n})_n=(K.truncLEXIsoCycles(n))\,K.iCycles(n).
\]

Source: the native upper boundary inclusion equation at index zero of the truncating embedding. -/
lemma ιTruncLE_endpoint_eq_cyclesChart_iCycles (K : CochainComplex C ℤ) (n : ℤ) :
    (K.ιTruncLE n).f n = (K.truncLEXIsoCycles n).hom ≫ K.iCycles n := by
  exact HomologicalComplex.ιTruncLE_f_eq_cyclesChart_iCycles K (embeddingUpIntLE n)
    (i := 0) (by simp) (by rw [boundaryLE_embeddingUpIntLE_iff])

end CochainComplex
