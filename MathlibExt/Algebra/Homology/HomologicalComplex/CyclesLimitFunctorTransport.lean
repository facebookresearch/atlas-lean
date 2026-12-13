/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesPreservesLimits
public import Mathlib.Algebra.Homology.Additive
public import MathlibExt.Algebra.Homology.ShortComplex.MapHomologyLeftExact

/-!
# Functor transport of cycle limits

A functor preserving zero morphisms and finite limits identifies the image of
the cycles with the cycles of the mapped complex. If it also preserves the
diagram shape, this identification commutes with the cycle-limit comparison.
The projection and naturality laws use the given limiting cones.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uI uJ vJ

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  [CategoryWithHomology C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  [CategoryWithHomology D]
  {I : Type uI} {c : ComplexShape I}
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F]

/-- The cycle comparison is natural in maps of complexes. -/
def cyclesFunctorCompMapIso (i : I) :
    cyclesFunctor C c i ⋙ F ≅ F.mapHomologicalComplex c ⋙ cyclesFunctor D c i := by
  let e : F.mapHomologicalComplex c ⋙ cyclesFunctor D c i ≅ cyclesFunctor C c i ⋙ F :=
    NatIso.ofComponents (fun K => ShortComplex.leftExactCyclesComparisonIso F (K.sc i))
      (fun {K L} f => ShortComplex.leftExactCyclesComparison_map_naturality F
        (K.sc i) (L.sc i) ((shortComplexFunctor C c i).map f))
  exact e.symm

/-- The cycle comparison commutes with the cycle inclusion. -/
@[reassoc]
theorem cyclesFunctorCompMapIso_i (K : HomologicalComplex C c) (i : I) :
    (cyclesFunctorCompMapIso F i).hom.app K ≫
        ((F.mapHomologicalComplex c).obj K).iCycles i = F.map (K.iCycles i) := by
  let e := ShortComplex.leftExactCyclesComparisonIso F (K.sc i)
  change e.inv ≫ ((F.mapHomologicalComplex c).obj K).iCycles i = F.map (K.iCycles i)
  apply (cancel_epi e.hom).1
  rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
  exact (ShortComplex.leftExactCyclesComparison_i F (K.sc i)).symm

section Diagrams

variable {J : Type uJ} [Category.{vJ} J]

/-- The cycle comparison on a diagram of complexes. -/
def cyclesFunctorCompMapDiagramIso (T : J ⥤ HomologicalComplex C c) (i : I) :
    (T ⋙ cyclesFunctor C c i) ⋙ F ≅
      (T ⋙ F.mapHomologicalComplex c) ⋙ cyclesFunctor D c i :=
  Functor.associator T (cyclesFunctor C c i) F ≪≫
    Functor.isoWhiskerLeft T (cyclesFunctorCompMapIso F i) ≪≫
      (Functor.associator T (F.mapHomologicalComplex c) (cyclesFunctor D c i)).symm

@[simp]
theorem cyclesFunctorCompMapDiagramIso_hom_app
    (T : J ⥤ HomologicalComplex C c) (i : I) (j : J) :
    (cyclesFunctorCompMapDiagramIso F T i).hom.app j =
      (cyclesFunctorCompMapIso F i).hom.app (T.obj j) := by
  simp only [cyclesFunctorCompMapDiagramIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id]

/-- Functor transport commutes with the cycle-limit comparison of a degreewise limiting cone. -/
theorem cycleConeLimitIso_mapOfFiniteLimits (c : ComplexShape I)
    [PreservesLimitsOfShape J F] {T : J ⥤ HomologicalComplex C c}
    (s : Cone T) (hEval : ∀ i : I, IsLimit ((eval C c i).mapCone s)) (i : I) :
    let t := (F.mapHomologicalComplex c).mapCone s
    let hMapped : ∀ j : I, IsLimit ((eval D c j).mapCone t) := fun j => by
      change IsLimit (F.mapCone ((eval C c j).mapCone s))
      exact isLimitOfPreserves F (hEval j)
    letI := hasLimit_cycles_of_eval s hEval i
    letI := hasLimit_cycles_of_eval t hMapped i
    letI : HasLimit ((T ⋙ cyclesFunctor C c i) ⋙ F) :=
      ⟨⟨⟨_, isLimitOfPreserves F (limit.isLimit (T ⋙ cyclesFunctor C c i))⟩⟩⟩
    let e := cyclesFunctorCompMapDiagramIso F T i
    F.map (cycleConeLimitIso s hEval i).hom ≫
        (preservesLimitIso F (T ⋙ cyclesFunctor C c i)).hom ≫
          (HasLimit.isoOfNatIso e).hom =
      (cyclesFunctorCompMapIso F i).hom.app s.pt ≫
        (cycleConeLimitIso t hMapped i).hom := by
  let t := (F.mapHomologicalComplex c).mapCone s
  let hMapped : ∀ j : I, IsLimit ((eval D c j).mapCone t) := fun j => by
    change IsLimit (F.mapCone ((eval C c j).mapCone s))
    exact isLimitOfPreserves F (hEval j)
  letI := hasLimit_cycles_of_eval s hEval i
  letI := hasLimit_cycles_of_eval t hMapped i
  letI : HasLimit ((T ⋙ cyclesFunctor C c i) ⋙ F) :=
    ⟨⟨⟨_, isLimitOfPreserves F (limit.isLimit (T ⋙ cyclesFunctor C c i))⟩⟩⟩
  let e := cyclesFunctorCompMapDiagramIso F T i
  change F.map (cycleConeLimitIso s hEval i).hom ≫
      (preservesLimitIso F (T ⋙ cyclesFunctor C c i)).hom ≫
        (HasLimit.isoOfNatIso e).hom =
    (cyclesFunctorCompMapIso F i).hom.app s.pt ≫
      (cycleConeLimitIso t hMapped i).hom
  apply limit.hom_ext
  intro j
  have he : e.hom.app j = (cyclesFunctorCompMapIso F i).hom.app (T.obj j) := by
    simp [e]
  calc
    (F.map (cycleConeLimitIso s hEval i).hom ≫
        (preservesLimitIso F (T ⋙ cyclesFunctor C c i)).hom ≫
          (HasLimit.isoOfNatIso e).hom) ≫
            limit.π ((T ⋙ F.mapHomologicalComplex c) ⋙ cyclesFunctor D c i) j =
      (F.map (cycleConeLimitIso s hEval i).hom ≫
        ((preservesLimitIso F (T ⋙ cyclesFunctor C c i)).hom ≫
          limit.π ((T ⋙ cyclesFunctor C c i) ⋙ F) j)) ≫ e.hom.app j := by
      rw [Category.assoc, Category.assoc, HasLimit.isoOfNatIso_hom_π]
      simp only [Category.assoc]
    _ = (F.map (cycleConeLimitIso s hEval i).hom ≫
        F.map (limit.π (T ⋙ cyclesFunctor C c i) j)) ≫
          (cyclesFunctorCompMapIso F i).hom.app (T.obj j) := by
      rw [preservesLimitIso_hom_π, he]
    _ = F.map ((cycleConeLimitIso s hEval i).hom ≫
        limit.π (T ⋙ cyclesFunctor C c i) j) ≫
          (cyclesFunctorCompMapIso F i).hom.app (T.obj j) := by
      rw [F.map_comp]
    _ = F.map (cyclesMap (s.π.app j) i) ≫
        (cyclesFunctorCompMapIso F i).hom.app (T.obj j) := by
      rw [cycleConeLimitIso_π]
    _ = (cyclesFunctorCompMapIso F i).hom.app s.pt ≫
        cyclesMap ((F.mapHomologicalComplex c).map (s.π.app j)) i :=
      (cyclesFunctorCompMapIso F i).hom.naturality (s.π.app j)
    _ = ((cyclesFunctorCompMapIso F i).hom.app s.pt ≫
        (cycleConeLimitIso t hMapped i).hom) ≫
          limit.π ((T ⋙ F.mapHomologicalComplex c) ⋙ cyclesFunctor D c i) j := by
      rw [Category.assoc, cycleConeLimitIso_π]
      rfl

variable [HasLimitsOfShape J C] [HasLimitsOfShape J D]
  [PreservesLimitsOfShape J F]

local instance mapComplex_preservesLimitsOfShape :
    PreservesLimitsOfShape J (F.mapHomologicalComplex c) :=
  HomologicalComplex.preservesLimitsOfShape_of_eval _ (fun i => by
    change PreservesLimitsOfShape J (eval C c i ⋙ F)
    infer_instance)

/-- The cycle-limit comparison transported along the coefficient functor. -/
def cyclesLimitFunctorTransportIso (T : J ⥤ HomologicalComplex C c) (i : I) :
    F.obj ((limit T).cycles i) ≅
      limit ((T ⋙ F.mapHomologicalComplex c) ⋙ cyclesFunctor D c i) :=
  F.mapIso (cycleConeLimitIso (limit.cone T)
    (fun k => isLimitOfPreserves (eval C c k) (limit.isLimit T)) i) ≪≫
      preservesLimitIso F (T ⋙ cyclesFunctor C c i) ≪≫
        (lim : (J ⥤ D) ⥤ D).mapIso (cyclesFunctorCompMapDiagramIso F T i)

/-- The transported projection is the image of the cycle projection followed by the cycle comparison. -/
@[reassoc]
theorem cyclesLimitFunctorTransportIso_hom_π
    (T : J ⥤ HomologicalComplex C c) (i : I) (j : J) :
    (cyclesLimitFunctorTransportIso F T i).hom ≫
        limit.π ((T ⋙ F.mapHomologicalComplex c) ⋙ cyclesFunctor D c i) j =
      F.map (cyclesMap (limit.π T j) i) ≫
        (cyclesFunctorCompMapIso F i).hom.app (T.obj j) := by
  simp only [cyclesLimitFunctorTransportIso, Iso.trans_hom,
    Functor.mapIso_hom, Category.assoc]
  change F.map ((cycleConeLimitIso (limit.cone T)
      (fun k => isLimitOfPreserves (eval C c k) (limit.isLimit T)) i).hom) ≫
    (preservesLimitIso F (T ⋙ cyclesFunctor C c i)).hom ≫
      limMap ((cyclesFunctorCompMapDiagramIso F T i).hom) ≫
        limit.π ((T ⋙ F.mapHomologicalComplex c) ⋙ cyclesFunctor D c i) j = _
  rw [limMap_π]
  simp only [Category.assoc, preservesLimitIso_hom_π_assoc,
    cyclesFunctorCompMapDiagramIso_hom_app]
  rw [← F.map_comp_assoc, cycleConeLimitIso_π]

/-- Functor transport commutes with the cycle-limit comparison on the mapped complex. -/
theorem cyclesLimitFunctorTransportIso_square
    (T : J ⥤ HomologicalComplex C c) (i : I) :
    (cyclesLimitFunctorTransportIso F T i).hom =
      (cyclesFunctorCompMapIso F i).hom.app (limit T) ≫
        cyclesMap ((preservesLimitIso (F.mapHomologicalComplex c) T).hom) i ≫
          (cycleConeLimitIso (limit.cone (T ⋙ F.mapHomologicalComplex c))
            (fun k => isLimitOfPreserves (eval D c k)
              (limit.isLimit (T ⋙ F.mapHomologicalComplex c))) i).hom := by
  apply limit.hom_ext
  intro j
  simp only [Category.assoc, cyclesLimitFunctorTransportIso_hom_π,
    cycleConeLimitIso_π]
  rw [← cyclesMap_comp, preservesLimitIso_hom_π]
  simpa only [Functor.comp_map, cyclesFunctor_map] using
    (cyclesFunctorCompMapIso F i).hom.naturality (limit.π T j)

/-- The transported cycle-limit comparison is natural in maps of diagrams. -/
@[reassoc]
theorem cyclesLimitFunctorTransportIso_naturality
    {T U : J ⥤ HomologicalComplex C c} (η : T ⟶ U) (i : I) :
    F.map (cyclesMap (limMap η) i) ≫ (cyclesLimitFunctorTransportIso F U i).hom =
      (cyclesLimitFunctorTransportIso F T i).hom ≫
        limMap (whiskerRight (whiskerRight η (F.mapHomologicalComplex c))
          (cyclesFunctor D c i)) := by
  apply limit.hom_ext
  intro j
  simp only [Category.assoc, cyclesLimitFunctorTransportIso_hom_π_assoc,
    limMap_π, cyclesLimitFunctorTransportIso_hom_π, whiskerRight_app, cyclesFunctor_map]
  rw [← F.map_comp_assoc, ← cyclesMap_comp, limMap_π, cyclesMap_comp, F.map_comp]
  simp only [Category.assoc]
  exact congrArg (fun a => F.map (cyclesMap (limit.π T j) i) ≫ a)
    (by simpa only [Functor.comp_map, cyclesFunctor_map] using
      (cyclesFunctorCompMapIso F i).hom.naturality (η.app j))

end Diagrams

end HomologicalComplex
