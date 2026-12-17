/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ComplexHomologyFunctorComparison
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Native exact-functor charts for the ordinary homology sequence

The original cycles, opcycles, and homology comparisons retain their defining
inclusion and quotient maps. Those maps determine the coefficient transport of
the native opcycles-to-cycles differential without an assumed boundary square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D]
    {I : Type uI} {c : ComplexShape I}
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **Native original cycle chart.**

For additive homology-preserving \(F:C\to D\) and any ordinary \(K\),
\(Z_i(F_cK)\simeq F(Z_iK)\).

Source: derived here.
-/
def homologySequenceCyclesIso (K : HomologicalComplex C c) (i : I) :
    ((F.mapHomologicalComplex c).obj K).cycles i ≅ F.obj (K.cycles i) :=
  (K.sc i).mapCyclesIso F

/-- **Native original opcycle chart.**

For the same ordinary \(K\),
\(Q_i(F_cK)\simeq F(Q_iK)\), where \(Q_i\) denotes native opcycles.

Source: derived here.
-/
def homologySequenceOpcyclesIso (K : HomologicalComplex C c) (i : I) :
    ((F.mapHomologicalComplex c).obj K).opcycles i ≅ F.obj (K.opcycles i) :=
  (K.sc i).mapOpcyclesIso F

/-- **Natural cycle comparison for every original complex map.**

For additive homology-preserving \(F:C\to D\), the actual cycle charts assemble to
\(Z_i\circ F_c\simeq F\circ Z_i\) on all ordinary complexes.

Source: derived here.
-/
def homologySequenceCyclesNatIso (i : I) :
    F.mapHomologicalComplex c ⋙ cyclesFunctor D c i ≅ cyclesFunctor C c i ⋙ F :=
  NatIso.ofComponents (fun K => homologySequenceCyclesIso F K i) (fun f =>
    ShortComplex.mapCyclesIso_hom_naturality ((shortComplexFunctor C c i).map f) F)

/-- **Natural opcycle comparison for every original complex map.**

The native opcycle charts assemble to
\(Q_i\circ F_c\simeq F\circ Q_i\), retaining every original quotient-map square.

Source: derived here.
-/
def homologySequenceOpcyclesNatIso (i : I) :
    F.mapHomologicalComplex c ⋙ opcyclesFunctor D c i ≅ opcyclesFunctor C c i ⋙ F :=
  NatIso.ofComponents (fun K => homologySequenceOpcyclesIso F K i) (fun f =>
    ShortComplex.mapOpcyclesIso_hom_naturality ((shortComplexFunctor C c i).map f) F)

/-- **Original cycle inclusion characteristic.**

The native cycle chart \(\zeta_i\) satisfies
\(F(\iota_i)\circ\zeta_i=\iota_i^{F_cK}\).

Source: derived here.
-/
@[reassoc]
theorem homologySequenceCyclesIso_hom_i (K : HomologicalComplex C c) (i : I) :
    (homologySequenceCyclesIso F K i).hom ≫ F.map (K.iCycles i) =
      ((F.mapHomologicalComplex c).obj K).iCycles i :=
  (K.sc i).mapCyclesIso_hom_iCycles F

/-- **Original opcycle quotient characteristic.**

The native opcycle chart \(\omega_i\) satisfies
\(\omega_i\circ p_i^{F_cK}=F(p_i)\).

Source: derived here.
-/
@[reassoc]
theorem homologySequenceOpcyclesIso_p_hom (K : HomologicalComplex C c) (i : I) :
    ((F.mapHomologicalComplex c).obj K).pOpcycles i ≫
        (homologySequenceOpcyclesIso F K i).hom = F.map (K.pOpcycles i) :=
  ((K.sc i).rightHomologyData.map F).pOpcycles_comp_opcyclesIso_hom

/-- **Original cycle-to-homology characteristic.**

The native homology chart \(\epsilon_i\) satisfies
\(\epsilon_i\circ\pi_i^{F_cK}=F(\pi_i)\circ\zeta_i\).

Source: derived here.
-/
@[reassoc]
theorem homologySequenceCyclesIso_hom_homologyπ (K : HomologicalComplex C c) (i : I) :
    ((F.mapHomologicalComplex c).obj K).homologyπ i ≫
        (CategoryTheory.Functor.complexHomologyFunctorIso F c i).hom.app K =
      (homologySequenceCyclesIso F K i).hom ≫ F.map (K.homologyπ i) := by
  let h := (K.sc i).leftHomologyData
  have hπ := (h.map F).homologyπ_comp_homologyIso_hom
  rw [CategoryTheory.Functor.complexHomologyFunctorIso_hom_app]
  change ((K.sc i).map F).homologyπ ≫ ((K.sc i).mapHomologyIso F).hom =
    ((K.sc i).mapCyclesIso F).hom ≫ F.map (K.sc i).homologyπ
  rw [h.mapHomologyIso_eq F, h.mapCyclesIso_eq F]
  simp only [Iso.trans_hom, Category.assoc, hπ]
  rw [← F.map_comp]
  have h0 := h.homologyπ_comp_homologyIso_hom
  rw [← h0, Category.assoc, Iso.inv_hom_id_assoc]

/-- **Original homology-to-opcycles characteristic.**

The same charts satisfy
\(\omega_i\circ\iota_{H,i}^{F_cK}=F(\iota_{H,i})\circ\epsilon_i\).

Source: derived here.
-/
@[reassoc]
theorem homologySequenceOpcyclesIso_homologyι_hom
    (K : HomologicalComplex C c) (i : I) :
    ((F.mapHomologicalComplex c).obj K).homologyι i ≫
        (homologySequenceOpcyclesIso F K i).hom =
      (CategoryTheory.Functor.complexHomologyFunctorIso F c i).hom.app K ≫
        F.map (K.homologyι i) := by
  apply (cancel_epi (((F.mapHomologicalComplex c).obj K).homologyπ i)).1
  rw [← Category.assoc, homology_π_ι_assoc, homologySequenceOpcyclesIso_p_hom]
  rw [← Category.assoc, homologySequenceCyclesIso_hom_homologyπ,
    Category.assoc, ← F.map_comp, homology_π_ι,
    homologySequenceCyclesIso_hom_i]

/-- **Exact transport of the native opcycles-to-cycles differential.**

For every original \(K\) and degrees \(i,j\),
\[
\zeta_j\circ d_{QZ}^{F_cK}=F(d_{QZ}^K)\circ\omega_i .
\]
The equation follows from the original quotient and inclusion characteristics.

Source: derived here.
-/
@[reassoc]
theorem homologySequenceOpcyclesToCycles_naturality
    (K : HomologicalComplex C c) (i j : I) :
    ((F.mapHomologicalComplex c).obj K).opcyclesToCycles i j ≫
        (homologySequenceCyclesIso F K j).hom =
      (homologySequenceOpcyclesIso F K i).hom ≫ F.map (K.opcyclesToCycles i j) := by
  haveI : Mono (F.map (K.iCycles j)) := inferInstance
  apply (cancel_mono (F.map (K.iCycles j))).1
  apply (cancel_epi (((F.mapHomologicalComplex c).obj K).pOpcycles i)).1
  rw [Category.assoc, homologySequenceCyclesIso_hom_i,
    pOpcycles_opcyclesToCycles_iCycles]
  rw [← Category.assoc, homologySequenceOpcyclesIso_p_hom, ← F.map_comp,
    ← F.map_comp, pOpcycles_opcyclesToCycles_iCycles]
  rfl

end HomologicalComplex
