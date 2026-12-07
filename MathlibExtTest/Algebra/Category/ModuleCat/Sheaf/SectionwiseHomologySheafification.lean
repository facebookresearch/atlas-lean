/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Algebra.Category.ModuleCat.Sheaf.SectionwiseHomologySheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.SheafOfFunctions
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
The diagonal map on the three-point space gives a native presheaf homology class with
middle section `(1,0)`. Its restrictions to the two proper covering opens are boundaries,
but globally a diagonal pair has equal coordinates. This class dies under the actual
sheafification unit.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped CategoryTheory.InternalSheafAlgebra

namespace SectionwiseHomologyTests

private inductive Point
  | a | b | c
  deriving DecidableEq

open Point

private instance : TopologicalSpace Point where
    IsOpen := fun s ↦ ∀ ⦃p : Point⦄, p ∈ s → c ∈ s
    isOpen_univ := fun _ _ ↦ Set.mem_univ c
    isOpen_inter := fun _ _ hs ht _ hp ↦ ⟨hs hp.1, ht hp.2⟩
    isOpen_sUnion := fun _ hs _ hp ↦ by
      obtain ⟨s, hfamily, hmem⟩ := Set.mem_sUnion.mp hp
      exact Set.mem_sUnion.mpr ⟨s, hfamily, hs s hfamily hmem⟩

private abbrev space : TopCat := TopCat.of Point

attribute [local instance] CommRingObj.ofSheaf

private abbrev site := Opens.grothendieckTopology space
private abbrev whole : Opens space := ⊤
private def leftOpen : Opens space := ⟨{p | p ≠ b}, fun _ _ ↦ by change c ≠ b; decide⟩
private def rightOpen : Opens space := ⟨{p | p ≠ a}, fun _ _ ↦ by change c ≠ a; decide⟩
private def branch (side : Bool) : Opens space := if side then rightOpen else leftOpen
private def intoWhole (side : Bool) : branch side ⟶ whole := homOfLE le_top
private theorem commonPoint (W : Opens space) {p : space} (hp : p ∈ W) : (c : space) ∈ W :=
  (show ∀ ⦃q : Point⦄, q ∈ W.carrier → c ∈ W.carrier from W.is_open') hp

private def tip : TopCat := @TopCat.of PUnit ⊥
private def sides : TopCat := @TopCat.of Bool ⊥
private def tipMap : tip ⟶ space := TopCat.ofHom ⟨fun _ : tip ↦ (c : space), continuous_const⟩
private def sidesMap : sides ⟶ space :=
  TopCat.ofHom ⟨fun t : sides ↦ if (show Bool from t) then b else a, continuous_bot⟩

private def integerSheaf (X : TopCat) : X.Sheaf CommRingCat.{0} where
  obj :=
    { obj := fun U ↦ CommRingCat.of (U.unop → ℤ)
      map := fun {U V} i ↦ CommRingCat.ofHom (RingHom.pi fun p : V.unop ↦
        Pi.evalRingHom (fun _ : U.unop ↦ ℤ) ⟨p.1, i.unop.le p.2⟩)
      map_id := by intro U; ext s p; rfl
      map_comp := by intro U V W i j; ext s p; rfl }
  property := (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget CommRingCat)).mpr
    (TopCat.Presheaf.toType_isSheaf X ℤ)

private abbrev scalarSheaf := (TopCat.Sheaf.pushforward CommRingCat tipMap).obj (integerSheaf tip)
private abbrev R := ModuleObj.underlyingRingSheaf site scalarSheaf
private abbrev T := ModuleObj.underlyingRingSheaf (Opens.grothendieckTopology sides)
  (integerSheaf sides)

private abbrev TipOver (W : Opens space) := (Opens.map tipMap).obj W
private abbrev SidesOver (W : Opens space) := (Opens.map sidesMap).obj W

private local instance :
    (Opens.map sidesMap).IsContinuous site (Opens.grothendieckTopology sides) :=
  Functor.isContinuous_of_coverPreserving
    (compatiblePreserving_opens_map sidesMap) (coverPreserving_opens_map sidesMap)

private def diagonal : R ⟶ ((Opens.map sidesMap).sheafPushforwardContinuous RingCat
    site (Opens.grothendieckTopology sides)).obj T where
  hom :=
    { app := fun W ↦ RingCat.ofHom (RingHom.pi fun t : SidesOver W.unop ↦
        Pi.evalRingHom (fun _ : TipOver W.unop ↦ ℤ)
          ⟨PUnit.unit, commonPoint W.unop t.2⟩)
      naturality := by intro U V i; exact RingCat.hom_ext (RingHom.ext fun _ ↦ rfl) }

private abbrev source := SheafOfModules.unit R
private abbrev target : SheafOfModules.{0} R :=
  (SheafOfModules.pushforward diagonal).obj (SheafOfModules.unit T)
private abbrev f : source ⟶ target := SheafOfModules.unitToPushforwardObjUnit diagonal

private def leftIndicator (W : Opens space) : target.val.obj (op W) :=
  fun t : SidesOver W ↦ if (show Bool from t.val) then 0 else 1

private theorem indicator_not_in_range :
    letI : Module (R.obj.obj (op whole)) (target.val.obj (op whole)) :=
      (target.val.obj (op whole)).isModule
    leftIndicator whole ∉ (f.val.app (op whole)).hom.range := by
  let : Module (R.obj.obj (op whole)) (target.val.obj (op whole)) :=
    (target.val.obj (op whole)).isModule
  rintro ⟨s, hs⟩
  have ha := congrArg (fun t : target.val.obj (op whole) ↦ t ⟨false, Set.mem_univ _⟩) hs
  have hb := congrArg (fun t : target.val.obj (op whole) ↦ t ⟨true, Set.mem_univ _⟩) hs
  exact one_ne_zero (ha.symm.trans hb)

private theorem indicator_locally_in_range (side : Bool) :
    ∃ s : source.val.obj (op (branch side)),
      f.val.app (op (branch side)) s =
        target.val.map (intoWhole side).op (leftIndicator whole) := by
  refine ⟨(fun _ : TipOver (branch side) ↦ if side then 0 else 1), ?_⟩
  funext t
  obtain ⟨x, hx⟩ := t
  cases side <;> cases x
  · rfl
  · exact False.elim (hx rfl)
  · exact False.elim (hx rfl)
  · rfl

private theorem covering : Sieve.generate (Presieve.ofArrows branch intoWhole) ∈ site whole := by
  apply (Opens.mem_grothendieckTopology space).mpr
  intro x _
  by_cases hx : x = (b : space)
  · refine ⟨branch true, intoWhole true, Sieve.le_generate _ _ _ (.mk true), ?_⟩
    subst x
    change b ≠ a
    decide
  · exact ⟨branch false, intoWhole false, Sieve.le_generate _ _ _ (.mk false), hx⟩

private def K : ShortComplex (SheafOfModules.{0} R) :=
  ShortComplex.mk f (0 : target ⟶ target) comp_zero

private abbrev L := K.map (SheafOfModules.forget R)
private abbrev e := L.cyclesIsoX₂ (by
  change (SheafOfModules.forget R).map (0 : target ⟶ target) = 0
  exact (SheafOfModules.forget R).map_zero _ _)

private def cycle (W : Opens space) : L.cycles.obj (op W) :=
  e.inv.app (op W) (leftIndicator W)

private abbrev q := L.homologyπ
private def globalClass : L.homology.obj (op whole) := q.app (op whole) (cycle whole)

private abbrev quotient := cokernel f.val
private def toQuotient : L.homology ⟶ quotient :=
  L.descHomology (L.iCycles ≫ cokernel.π f.val) (by
    let p : L.X₂ ⟶ quotient := cokernel.π f.val
    change L.toCycles ≫ L.iCycles ≫ p = 0
    exact (Category.assoc L.toCycles L.iCycles p).symm.trans
      ((congrArg (· ≫ p) L.toCycles_i).trans (cokernel.condition f.val)))

private theorem globalClass_ne_zero : globalClass ≠ 0 := by
  have hp : q ≫ toQuotient = L.iCycles ≫ cokernel.π f.val := L.π_descHomology _ _
  have hi : L.iCycles.app (op whole) (cycle whole) = leftIndicator whole :=
    congrArg (fun k : target.val ⟶ target.val ↦ k.app (op whole) (leftIndicator whole))
      e.inv_hom_id
  have h : toQuotient.app (op whole) globalClass =
      (cokernel.π f.val).app (op whole) (leftIndicator whole) :=
    (congrArg (fun k : L.cycles ⟶ quotient ↦ k.app (op whole) (cycle whole)) hp).trans
      (congrArg ((cokernel.π f.val).app (op whole)) hi)
  intro hz
  have hq := ModuleObj.presheafCokernelSectionEquiv_π site scalarSheaf f
    (op whole) (leftIndicator whole)
  rw [hz] at h
  exact indicator_not_in_range ((Submodule.Quotient.mk_eq_zero _).mp
    ((hq.symm.trans (congrArg (ModuleObj.presheafCokernelSectionEquiv site scalarSheaf f (op whole))
      (h.symm.trans (map_zero (toQuotient.app (op whole)).hom)))).trans (map_zero _)))

private theorem restricts_to_zero (side : Bool) :
    L.homology.map (intoWhole side).op globalClass = 0 := by
  let i := intoWhole side
  let V := branch side
  obtain ⟨s, hs⟩ := indicator_locally_in_range side
  have hcycle : L.cycles.map i.op (cycle whole) = L.toCycles.app (op V) s := by
    apply ((PresheafOfModules.evaluation R.obj (op V)).mapIso e).toLinearEquiv.injective
    have hl := PresheafOfModules.naturality_apply e.hom i.op (cycle whole)
    have hi : e.hom.app (op whole) (cycle whole) = leftIndicator whole :=
      congrArg (fun k : target.val ⟶ target.val ↦ k.app (op whole) (leftIndicator whole))
        e.inv_hom_id
    have hr : e.hom.app (op V) (L.toCycles.app (op V) s) = f.val.app (op V) s :=
      congrArg (fun k : source.val ⟶ target.val ↦ k.app (op V) s) L.toCycles_i
    exact hl.trans ((congrArg (fun t : target.val.obj (op whole) ↦ target.val.map i.op t) hi).trans
      (hs.symm.trans hr.symm))
  exact (PresheafOfModules.naturality_apply q i.op (cycle whole)).symm.trans
    ((congrArg (q.app (op V)) hcycle).trans
      (congrArg (fun k : source.val ⟶ L.homology ↦ k.app (op V) s)
        L.toCycles_comp_homologyπ))

private abbrev associated := (PresheafOfModules.sheafification (𝟙 R.obj)).obj L.homology
private abbrev η := CategoryTheory.toSheafify site L.homology.presheaf
private abbrev carrier := associated.val.presheaf ⋙ forget Ab

private theorem unit_kills_globalClass : η.app (op whole) globalClass = 0 := by
  have hs : Presheaf.IsSheaf site carrier :=
    (Presheaf.isSheaf_iff_isSheaf_comp site associated.val.presheaf (forget Ab)).mp
      associated.isSheaf
  have hsep : Presieve.IsSeparatedFor carrier (Presieve.ofArrows branch intoWhole) :=
    (Presieve.isSeparatedFor_iff_generate).mpr (hs.isSheafFor _ covering).isSeparatedFor
  apply hsep.ext
  intro V i hi
  cases hi with
  | mk side =>
    have hn := congrArg (fun k : L.homology.presheaf.obj (op whole) ⟶
      associated.val.presheaf.obj (op (branch side)) ↦ k globalClass)
      (η.naturality (intoWhole side).op)
    exact hn.symm.trans ((congrArg (fun t : L.homology.obj (op (branch side)) ↦
      η.app (op (branch side)) t) (restricts_to_zero side)).trans
        ((map_zero (η.app (op (branch side))).hom).trans
          (map_zero (associated.val.presheaf.map (intoWhole side).op).hom).symm))

/-- The nonzero global class maps to zero under the native unit and the comparison to the
native homology sheaf. The unit vanishing is checked directly on the two proper opens. -/
example : globalClass ≠ 0 ∧ η.app (op whole) globalClass = 0 ∧
    (ModuleObj.sectionwiseHomologyComparison site scalarSheaf K).app (op whole) globalClass =
      0 := by
  refine ⟨globalClass_ne_zero, unit_kills_globalClass, ?_⟩
  let A := ModuleObj.sectionwiseHomologySheafificationIso site scalarSheaf K
  have h := congrArg (fun k : L.homology.presheaf ⟶ K.homology.val.presheaf ↦
    k.app (op whole) globalClass) (ModuleObj.sectionwiseHomologySheafificationIso_unit
      site scalarSheaf K)
  change A.hom.val.app (op whole) (η.app (op whole) globalClass) = _ at h
  exact h.symm.trans ((congrArg (A.hom.val.app (op whole)) unit_kills_globalClass).trans
    (map_zero (A.hom.val.app (op whole)).hom))

/-- The nonzero class also belongs to the native homology of the complex of global
section modules, via the exact evaluation functor. -/
example :
    let ev := PresheafOfModules.evaluation R.obj (op whole)
    ∃ x : (L.map ev).homology, x ≠ 0 ∧ (L.mapHomologyIso ev).hom x = globalClass := by
  let ev := PresheafOfModules.evaluation R.obj (op whole)
  let h := (L.mapHomologyIso ev).toLinearEquiv
  refine ⟨h.symm globalClass, ?_, h.apply_symm_apply globalClass⟩
  intro hz
  exact globalClass_ne_zero ((h.apply_symm_apply globalClass).symm.trans
    ((congrArg h hz).trans (map_zero h)))

private def doubledComplex : ShortComplex (SheafOfModules.{0} R) :=
  ShortComplex.mk (f + f) (0 : target ⟶ target) comp_zero

private abbrev doubledPresheaf := doubledComplex.map (SheafOfModules.forget R)

private abbrev doubledCyclesIso := doubledPresheaf.cyclesIsoX₂ (by
  change (SheafOfModules.forget R).map (0 : target ⟶ target) = 0
  exact (SheafOfModules.forget R).map_zero _ _)

private def oddGlobalCycle : doubledPresheaf.cycles.obj (op whole) :=
  doubledCyclesIso.inv.app (op whole) (leftIndicator whole)

/-- For the twice-diagonal differential, the native comparison sends the class of `(1,0)`
to a class that remains nonzero on the proper left open. -/
example : doubledComplex.homology.val.map (intoWhole false).op
    ((ModuleObj.sectionwiseHomologyComparison site scalarSheaf doubledComplex).app (op whole)
      (doubledPresheaf.homologyπ.app (op whole) oddGlobalCycle)) ≠ 0 := by
  let D := doubledComplex
  let P := doubledPresheaf
  let E := ModuleObj.sectionwiseCyclesIso site scalarSheaf D
  let t : D.cycles.val.obj (op whole) := E.hom.app (op whole) oddGlobalCycle
  let i := intoWhole false
  have hdesc : P.homologyπ ≫ ModuleObj.sectionwiseHomologyComparison site scalarSheaf D =
      E.hom ≫ D.homologyπ.val := by
    unfold ModuleObj.sectionwiseHomologyComparison
    exact P.π_descHomology _ _
  have hπ := congrArg (fun k : P.cycles ⟶ D.homology.val ↦ k.app (op whole) oddGlobalCycle) hdesc
  have hi : E.hom ≫ D.iCycles.val = P.iCycles := by
    unfold E ModuleObj.sectionwiseCyclesIso
    exact P.isoCyclesOfIsLimit_inv_ι
      (isLimitForkMapOfIsLimit' (SheafOfModules.forget R) D.iCycles_g D.cyclesIsKernel)
  have hodd : D.iCycles.val.app (op whole) t = leftIndicator whole :=
    (congrArg (fun k : P.cycles ⟶ target.val ↦ k.app (op whole) oddGlobalCycle) hi).trans
      (congrArg (fun k : target.val ⟶ target.val ↦ k.app (op whole) (leftIndicator whole))
        doubledCyclesIso.inv_hom_id)
  intro hz
  let u : D.cycles.val.obj (op leftOpen) := D.cycles.val.map i.op t
  have hzero : D.homologyπ.val.app (op leftOpen) u = 0 :=
    (PresheafOfModules.naturality_apply D.homologyπ.val i.op t).trans
      ((congrArg (fun z : D.homology.val.obj (op whole) ↦ D.homology.val.map i.op z)
        hπ).symm.trans hz)
  obtain ⟨B, hB, hboundary⟩ := (ModuleObj.internalHomologyπ_eq_zero_iff_local_boundaries
    site scalarSheaf D leftOpen u).1 hzero
  have ha : (a : space) ∈ leftOpen := by change a ≠ b; decide
  obtain ⟨W, j, hj, hjmem⟩ := (Opens.mem_grothendieckTopology space).mp hB a ha
  obtain ⟨s, hs⟩ := hboundary j hj
  have hn : D.iCycles.val.app (op leftOpen) u =
      target.val.map i.op (leftIndicator whole) :=
    (PresheafOfModules.naturality_apply D.iCycles.val i.op t).trans
      (congrArg (fun z : target.val.obj (op whole) ↦ target.val.map i.op z) hodd)
  have hr : D.f.val.app (op W) s =
      target.val.map j.op (target.val.map i.op (leftIndicator whole)) :=
    (congrArg (fun k : source ⟶ target ↦ k.val.app (op W) s) D.toCycles_i).symm.trans
      ((congrArg (D.iCycles.val.app (op W)) hs).trans
        ((PresheafOfModules.naturality_apply D.iCycles.val j.op u).trans
          (congrArg (fun z : target.val.obj (op leftOpen) ↦ target.val.map j.op z) hn)))
  let x : SidesOver W := ⟨false, hjmem⟩
  let n := s ⟨PUnit.unit, commonPoint W hjmem⟩
  have hparity : n + n = (1 : ℤ) :=
    congrArg (fun z : target.val.obj (op W) ↦ z x) hr
  omega

end SectionwiseHomologyTests
