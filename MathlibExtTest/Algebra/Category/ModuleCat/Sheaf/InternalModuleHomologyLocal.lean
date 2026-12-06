/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleHomologyLocal
import MathlibExtTest.CategoryTheory.Sites.InternalCommRingEquivalenceTests
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Sites.PreservesSheafification

/-! On the proper singleton of the Sierpiński site, the cycle with first coordinate
one survives modulo twice the first-coordinate projection, while the cycle with first
coordinate two is a boundary. Both classes use the native short-complex homology. -/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped CategoryTheory.InternalSheafAlgebra

namespace InternalModuleHomologyLocalTests

open InternalRingSheafTests

attribute [local instance] CommRingObj.ofSheaf

private abbrev coefficients := ModuleObj.underlyingRingSheaf site ringSheaf

private abbrev pairsPresheaf : PresheafOfModules.{0} coefficients.obj where
  obj U := by
    letI : Module (coefficients.obj.obj U) (U.unop → ℤ × ℤ) := by
      change Module (U.unop → ℤ) (U.unop → ℤ × ℤ)
      infer_instance
    exact ModuleCat.of (coefficients.obj.obj U) (U.unop → ℤ × ℤ)
  map {U V} f := ConcreteCategory.ofHom (C := ModuleCat (coefficients.obj.obj U))
    { toFun := fun (s : U.unop → ℤ × ℤ) (x : V.unop) ↦ s ⟨x.1, f.unop.le x.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

private abbrev pairs : SheafOfModules.{0} coefficients where
  val := pairsPresheaf
  isSheaf := (Presheaf.isSheaf_iff_isSheaf_comp site _ (forget Ab)).mpr
    (TopCat.Presheaf.toType_isSheaf space (ℤ × ℤ))

private def keep (first : Bool) : pairs ⟶ pairs where
  val :=
    { app := fun U ↦ by
        letI : Module (coefficients.obj.obj U) (pairs.val.obj U) := (pairs.val.obj U).isModule
        exact ConcreteCategory.ofHom (C := ModuleCat (coefficients.obj.obj U))
          { toFun := fun (s : U.unop → ℤ × ℤ) (x : U.unop) ↦
              if first then ((s x).1, 0) else (0, (s x).2)
            map_add' _ _ := by cases first <;> rfl
            map_smul' r s := by
              let r' : U.unop → ℤ := r
              let s' : U.unop → ℤ × ℤ := s
              change (fun x ↦ if first then (r' x * (s' x).1, 0)
                  else (0, r' x * (s' x).2)) =
                (fun x ↦ (r' x * (if first then ((s' x).1, 0) else (0, (s' x).2)).1,
                  r' x * (if first then ((s' x).1, 0) else (0, (s' x).2)).2))
              cases first <;> funext x <;> simp }
      naturality _ := by cases first <;> exact ModuleCat.hom_ext rfl }

private theorem killed : keep true ≫ keep false = 0 := by
  apply SheafOfModules.hom_ext
  ext U
  rfl

private abbrev E := ModuleObj.moduleSheafEquivalence site ringSheaf
private abbrev doubled : pairs ⟶ pairs := keep true + keep true
private def ordinary : ShortComplex (SheafOfModules.{0} coefficients) :=
  ShortComplex.mk doubled (keep false) (by rw [Preadditive.add_comp, killed, zero_add])

private abbrev oddSection : pairs.val.obj onePoint := fun _ ↦ ((1 : ℤ), 0)

private def oddCycle : ordinary.cycles.val.obj onePoint :=
  (ordinary.liftCycles (keep true) killed).val.app onePoint oddSection

private theorem oddCycle_readback : ordinary.iCycles.val.app onePoint oddCycle = oddSection :=
  congrArg (fun q : pairs ⟶ pairs ↦ q.val.app onePoint oddSection)
    (ordinary.liftCycles_i (keep true) killed)

private def evenCycle : ordinary.cycles.val.obj onePoint :=
  ordinary.toCycles.val.app onePoint oddSection

private abbrev F := E.inverse
private abbrev classOf := F.map ordinary.homologyπ

/-- The class of a boundary vanishes by the local-lift direction of the criterion. -/
example : classOf.hom.hom.app onePoint evenCycle = (0 : ordinary.homology.val.obj onePoint) := by
  apply (ModuleObj.internalHomologyπ_eq_zero_iff_local_boundaries site ringSheaf
    ordinary singleton evenCycle).2
  refine ⟨⊤, site.top_mem _, ?_⟩
  intro W i _
  exact ⟨pairs.val.map i.op oddSection,
    PresheafOfModules.naturality_apply ordinary.toCycles.val i.op oddSection⟩

private theorem oddClass_ne_zero :
    classOf.hom.hom.app onePoint oddCycle ≠ (0 : ordinary.homology.val.obj onePoint) := by
  intro h
  obtain ⟨D, hD, hlift⟩ := (ModuleObj.internalHomologyπ_eq_zero_iff_local_boundaries
    site ringSheaf ordinary singleton oddCycle).1 h
  let a : space := (0 : Fin 2)
  have ha : a ∈ singleton := rfl
  obtain ⟨W, i, hi, hW⟩ := (Opens.mem_grothendieckTopology space).mp hD a ha
  obtain ⟨s, hs⟩ := hlift i hi
  let x : W := ⟨a, hW⟩
  have hnat : ordinary.iCycles.val.app (op W) (ordinary.cycles.val.map i.op oddCycle) =
      pairs.val.map i.op (ordinary.iCycles.val.app onePoint oddCycle) :=
    PresheafOfModules.naturality_apply ordinary.iCycles.val i.op oddCycle
  have hi₁ : ordinary.f.val.app (op W) s =
      ordinary.iCycles.val.app (op W) (ordinary.toCycles.val.app (op W) s) :=
    (congrArg (fun k : pairs ⟶ pairs ↦ k.val.app (op W) s) ordinary.toCycles_i).symm
  have hi₂ : ordinary.iCycles.val.app (op W) (ordinary.toCycles.val.app (op W) s) =
      ordinary.iCycles.val.app (op W) (ordinary.cycles.val.map i.op oddCycle) :=
    congrArg (fun t : ordinary.cycles.val.obj (op W) ↦ ordinary.iCycles.val.app (op W) t) hs
  have hi₃ : pairs.val.map i.op (ordinary.iCycles.val.app onePoint oddCycle) =
      pairs.val.map i.op oddSection :=
    congrArg (fun t : pairs.val.obj onePoint ↦ pairs.val.map i.op t) oddCycle_readback
  have hmid : ordinary.f.val.app (op W) s = pairs.val.map i.op oddSection :=
    hi₁.trans (hi₂.trans (hnat.trans hi₃))
  have hodd := congrArg (fun t : pairs.val.obj (op W) ↦ (t x).1) hmid
  change (s x).1 + (s x).1 = (1 : ℤ) at hodd
  omega

/-- The nonzero native homology class on the proper singleton has local cycle representatives
along the actual internal homology quotient map. -/
example : ∃ s : ordinary.homology.val.obj onePoint, s ≠ 0 ∧
    ∃ K : Sieve singleton, K ∈ site singleton ∧
      ∀ ⦃W : Opens space⦄ (i : W ⟶ singleton), K i →
        ∃ t : ordinary.cycles.val.obj (op W),
          classOf.hom.hom.app (op W) t = ordinary.homology.val.map i.op s :=
  ⟨classOf.hom.hom.app onePoint oddCycle, oddClass_ne_zero,
    ModuleObj.internalHomologyπ_exists_local_cycles site ringSheaf ordinary singleton _⟩

/-- A cycle supplied by the covering-sieve theorem has odd first coordinate at the retained
point. The parity comes from lifting the difference of the cycles as a local boundary, not
from choosing the original representative again. -/
example : ∃ (V : Opens space) (i : V ⟶ singleton) (x : V)
    (t : ordinary.cycles.val.obj (op V)),
    classOf.hom.hom.app (op V) t =
      ordinary.homology.val.map i.op (classOf.hom.hom.app onePoint oddCycle) ∧
    ∃ n : ℤ, (ordinary.iCycles.val.app (op V) t x).1 = 2 * n + 1 := by
  let hclass : ordinary.homology.val.obj onePoint := classOf.hom.hom.app onePoint oddCycle
  obtain ⟨K, hK, hrep⟩ := ModuleObj.internalHomologyπ_exists_local_cycles
    site ringSheaf ordinary singleton hclass
  let a : space := (0 : Fin 2)
  have ha : a ∈ singleton := rfl
  obtain ⟨V, i, hi, hV⟩ := (Opens.mem_grothendieckTopology space).mp hK a ha
  obtain ⟨t, ht⟩ := hrep i hi
  let x : V := ⟨a, hV⟩
  refine ⟨V, i, x, t, ht, ?_⟩
  let r : ordinary.cycles.val.obj (op V) := ordinary.cycles.val.map i.op oddCycle
  let d : ordinary.cycles.val.obj (op V) := t - r
  have hr : ordinary.homologyπ.val.app (op V) r = ordinary.homology.val.map i.op hclass :=
    PresheafOfModules.naturality_apply ordinary.homologyπ.val i.op oddCycle
  have hclasses : ordinary.homologyπ.val.app (op V) t =
      ordinary.homologyπ.val.app (op V) r := ht.trans hr.symm
  have hd : classOf.hom.hom.app (op V) d = (0 : ordinary.homology.val.obj (op V)) := by
    change ordinary.homologyπ.val.app (op V) (t - r) = 0
    exact (map_sub (ordinary.homologyπ.val.app (op V)).hom t r).trans
      (sub_eq_zero.mpr hclasses)
  obtain ⟨D, hD, hlift⟩ := (ModuleObj.internalHomologyπ_eq_zero_iff_local_boundaries
    site ringSheaf ordinary V d).1 hd
  obtain ⟨W, j, hj, hW⟩ := (Opens.mem_grothendieckTopology space).mp hD a hV
  obtain ⟨s, hs⟩ := hlift j hj
  let y : W := ⟨a, hW⟩
  have hfirst : ordinary.f.val.app (op W) s =
      ordinary.iCycles.val.app (op W) (ordinary.toCycles.val.app (op W) s) :=
    (congrArg (fun k : pairs ⟶ pairs ↦ k.val.app (op W) s) ordinary.toCycles_i).symm
  have hrestrict : ordinary.iCycles.val.app (op W) (ordinary.cycles.val.map j.op d) =
      pairs.val.map j.op (ordinary.iCycles.val.app (op V) d) :=
    PresheafOfModules.naturality_apply ordinary.iCycles.val j.op d
  have hmid : ordinary.f.val.app (op W) s =
      pairs.val.map j.op (ordinary.iCycles.val.app (op V) d) :=
    hfirst.trans ((congrArg (fun t' : ordinary.cycles.val.obj (op W) ↦
      ordinary.iCycles.val.app (op W) t') hs).trans hrestrict)
  have heven : (s y).1 + (s y).1 = (ordinary.iCycles.val.app (op V) d x).1 :=
    congrArg (fun t' : pairs.val.obj (op W) ↦ (t' y).1) hmid
  have hodd : (ordinary.iCycles.val.app (op V) r x).1 = 1 := by
    have hread : ordinary.iCycles.val.app (op V) r = pairs.val.map i.op oddSection :=
      (PresheafOfModules.naturality_apply ordinary.iCycles.val i.op oddCycle).trans
        (congrArg (fun t' : pairs.val.obj onePoint ↦ pairs.val.map i.op t') oddCycle_readback)
    exact congrArg (fun t' : pairs.val.obj (op V) ↦ (t' x).1) hread
  have hdiff : (ordinary.iCycles.val.app (op V) d x).1 =
      (ordinary.iCycles.val.app (op V) t x).1 - (ordinary.iCycles.val.app (op V) r x).1 :=
    congrArg (fun t' : pairs.val.obj (op V) ↦ (t' x).1)
      (map_sub (ordinary.iCycles.val.app (op V)).hom t r)
  exact ⟨(s y).1, by omega⟩

end InternalModuleHomologyLocalTests
