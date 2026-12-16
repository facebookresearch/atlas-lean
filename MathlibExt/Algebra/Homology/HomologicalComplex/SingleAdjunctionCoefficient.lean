/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesAdjunction
public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesFunctorComparison
public import MathlibExt.Algebra.Homology.HomologicalComplex.OpcyclesAdjunction
public import MathlibExt.Algebra.Homology.HomologicalComplex.OpcyclesFunctorComparison

/-!
# Coefficient compatibility of the two native single adjunctions

**Mathematical context.**
The ambient categories carry the native zero morphisms and homology objects required by the
displayed functors. Complex shapes and degrees are arbitrary, including self-loops. Singles use
a native zero object; cycles are outgoing kernels and opcycles are incoming cokernels.

The local preservation assumptions in the statements apply only to their actual chosen kernel,
cokernel, limit or colimit diagrams; no ambient completeness is required.

**Source:** Derived here from Mathlib’s native constructors and universal properties.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

universe u v w h a

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  [CategoryWithHomology C]
variable {D : Type w} [Category.{h} D] [HasZeroMorphisms D] [HasZeroObject D]
  [CategoryWithHomology D]
variable (H : C ⥤ D) [H.PreservesZeroMorphisms]
variable {ι : Type a} [DecidableEq ι] (c : ComplexShape ι) (i : ι)

/-- **The mapped native single-to-cycles correspondence uses the actual kernel comparison.**
Let C,D have zero morphisms, zero objects and native homology. For any shape c and degree i,
S_i,Z_i,Q_i are the native single, outgoing kernel and incoming cokernel. H:C⥤D preserves zero
morphisms.
The mapped native single-to-cycles correspondence uses the actual kernel comparison.
\[ H(Z_iK)\longrightarrow Z_i(HK),\qquad Q_i(HK)\longrightarrow H(Q_iK) \]
**Source:** Derived here from native single and cycle component equations.
-/
lemma fromSingleCyclesEquiv_map (A : C) (K : HomologicalComplex C c)
    (f : (single C c i).obj A ⟶ K) :
    H.map (fromSingleCyclesEquiv C c i A K f) ≫ H.cyclesComparison c i K =
      fromSingleCyclesEquiv D c i (H.obj A) ((H.mapHomologicalComplex c).obj K)
        ((singleMapHomologicalComplex H c i).inv.app A ≫
          (H.mapHomologicalComplex c).map f) := by
  apply (cancel_mono (((H.mapHomologicalComplex c).obj K).iCycles i)).1
  simp only [Category.assoc, Functor.cyclesComparison_iCycles,
    fromSingleCyclesEquiv_apply_iCycles, HomologicalComplex.comp_f,
    singleMapHomologicalComplex_inv_app_self, Iso.inv_hom_id_assoc]
  change H.map (fromSingleCyclesEquiv C c i A K f) ≫ H.map (K.iCycles i) =
    H.map (singleObjXSelf c i A).inv ≫ H.map (f.f i)
  rw [← H.map_comp, fromSingleCyclesEquiv_apply_iCycles, H.map_comp]

/-- **The mapped native incoming descent uses the actual cokernel comparison.**
Let C,D have zero morphisms, zero objects and native homology. For any shape c and degree i,
S_i,Z_i,Q_i are the native single, outgoing kernel and incoming cokernel. H:C⥤D preserves zero
morphisms.
The mapped native incoming descent uses the actual cokernel comparison.
\[ H(Z_iK)\longrightarrow Z_i(HK),\qquad Q_i(HK)\longrightarrow H(Q_iK) \]
**Source:** Derived here from native single and cycle component equations.
-/
lemma toSingleOpcyclesEquiv_symm_map (A : C) (K : HomologicalComplex C c)
    (f : K ⟶ (single C c i).obj A) :
    (toSingleOpcyclesEquiv D c i ((H.mapHomologicalComplex c).obj K) (H.obj A)).symm
        ((H.mapHomologicalComplex c).map f ≫ (singleMapHomologicalComplex H c i).hom.app A) =
      H.opcyclesComparison c i K ≫ H.map ((toSingleOpcyclesEquiv C c i K A).symm f) := by
  apply (cancel_epi (((H.mapHomologicalComplex c).obj K).pOpcycles i)).1
  simp only [Category.assoc, pOpcycles_toSingleOpcyclesEquiv_symm,
    HomologicalComplex.comp_f, singleMapHomologicalComplex_hom_app_self,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    Functor.pOpcycles_opcyclesComparison_assoc]
  change H.map (f.f i) ≫ H.map (singleObjXSelf c i A).hom =
    H.map (K.pOpcycles i) ≫ H.map ((toSingleOpcyclesEquiv C c i K A).symm f)
  rw [← H.map_comp, ← H.map_comp, pOpcycles_toSingleOpcyclesEquiv_symm]

end HomologicalComplex
