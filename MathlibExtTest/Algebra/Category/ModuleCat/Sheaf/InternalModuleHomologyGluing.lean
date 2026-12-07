/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleHomologyGluing
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.Topology.Sheaves.SheafOfFunctions

/-!
The two proper opens of a three-point space carry cycles with first coordinates five and seven.
Their difference on the common point is a nonzero boundary. The glued homology class restricts
to the native class of the first-coordinate unit on both opens.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped CategoryTheory.InternalSheafAlgebra

namespace InternalModuleHomologyGluingTests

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
private def integerSheaf (X : TopCat) : X.Sheaf CommRingCat.{0} where
  obj :=
    { obj := fun U ↦ CommRingCat.of (U.unop → ℤ)
      map := fun {U V} i ↦ CommRingCat.ofHom (RingHom.pi fun p : V.unop ↦
        Pi.evalRingHom (fun _ : U.unop ↦ ℤ) ⟨p.1, i.unop.le p.2⟩)
      map_id := by intro U; ext s p; rfl
      map_comp := by intro U V W i j; ext s p; rfl }
  property := (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget CommRingCat)).mpr
    (TopCat.Presheaf.toType_isSheaf X ℤ)

private abbrev ringSheaf := integerSheaf space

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

private theorem covering : Sieve.generate (Presieve.ofArrows branch intoWhole) ∈ site whole := by
  apply (Opens.mem_grothendieckTopology space).mpr
  intro x _
  by_cases hx : x = (b : space)
  · refine ⟨branch true, intoWhole true, Sieve.le_generate _ _ _ (.mk true), ?_⟩
    subst x
    change b ≠ a
    decide
  · exact ⟨branch false, intoWhole false, Sieve.le_generate _ _ _ (.mk false), hx⟩

private abbrev cover : Presieve whole := Presieve.ofArrows branch intoWhole
private abbrev oddSection : pairs.val.obj (op whole) := fun _ ↦ ((1 : ℤ), 0)
private def oddCycle : ordinary.cycles.val.obj (op whole) :=
  (ordinary.liftCycles (keep true) killed).val.app (op whole) oddSection

private def seed (V : Opens space) : pairs.val.obj (op V) := by
  classical
  exact fun _ ↦ (if (a : space) ∈ V then (2 : ℤ) else 3, 0)

private def baseCycle {V : Opens space} (i : V ⟶ whole) : ordinary.cycles.val.obj (op V) :=
  ordinary.cycles.val.map i.op oddCycle

private def family {V : Opens space} (i : V ⟶ whole) (_ : cover i) :
    ordinary.cycles.val.obj (op V) :=
  baseCycle i + ordinary.toCycles.val.app (op V) (seed V)

private abbrev restrictPairs {V X : Opens space} (j : X ⟶ V)
    (s : pairs.val.obj (op V)) : pairs.val.obj (op X) := pairs.val.map j.op s

private abbrev restrictCycles {V X : Opens space} (j : X ⟶ V)
    (s : ordinary.cycles.val.obj (op V)) : ordinary.cycles.val.obj (op X) :=
  ordinary.cycles.val.map j.op s

private theorem overlap_boundary {V W X : Opens space} (j : X ⟶ V) (k : X ⟶ W)
    {i : V ⟶ whole} {l : W ⟶ whole} (hi : cover i) (hl : cover l)
    (hjk : j ≫ i = k ≫ l) :
    ordinary.toCycles.val.app (op X) (restrictPairs j (seed V) - restrictPairs k (seed W)) =
      restrictCycles j (family i hi) - restrictCycles k (family l hl) := by
  let P := ordinary.cycles.val
  let x : P.obj (op X) := P.map j.op (baseCycle i)
  let y : P.obj (op X) := P.map k.op (baseCycle l)
  have hbase : x = y :=
    (P.map_comp_apply i.op j.op oddCycle).symm.trans
      ((P.congr_map_apply (congrArg Quiver.Hom.op hjk) oddCycle).trans
        (P.map_comp_apply l.op k.op oddCycle))
  let L := ordinary.toCycles.val.app (op X)
  let v : pairs.val.obj (op X) := pairs.val.map j.op (seed V)
  let w : pairs.val.obj (op X) := pairs.val.map k.op (seed W)
  have hleft : P.map j.op (family i hi) = x + L v :=
    (map_add (P.map j.op).hom _ _).trans
      (congrArg (x + ·)
        (PresheafOfModules.naturality_apply ordinary.toCycles.val j.op (seed V)).symm)
  have hright : P.map k.op (family l hl) = y + L w :=
    (map_add (P.map k.op).hom _ _).trans
      (congrArg (y + ·)
        (PresheafOfModules.naturality_apply ordinary.toCycles.val k.op (seed W)).symm)
  have rhs : (x + L v) - (y + L w) = L v - L w := by
    rw [hbase]
    abel
  exact (map_sub L.hom v w).trans
    ((congrArg₂ (fun a b : P.obj (op X) ↦ a - b) hleft hright).trans rhs).symm

private def overlap : Opens space := leftOpen ⊓ rightOpen
private abbrev intoLeft : overlap ⟶ leftOpen := homOfLE inf_le_left
private abbrev intoRight : overlap ⟶ rightOpen := homOfLE inf_le_right
private abbrev center : overlap := ⟨c, ⟨by change c ≠ b; decide, by change c ≠ a; decide⟩⟩

/-- The two cycles really differ on the overlap: the native cycle inclusion reads `-2`
from their difference at the common point. -/
example : (ordinary.iCycles.val.app (op overlap)
    (restrictCycles intoLeft (family (intoWhole false) (.mk false)) -
      restrictCycles intoRight (family (intoWhole true) (.mk true))) center).1 = -2 := by
  classical
  let s : pairs.val.obj (op overlap) :=
    restrictPairs intoLeft (seed leftOpen) - restrictPairs intoRight (seed rightOpen)
  have h := overlap_boundary intoLeft intoRight (.mk false) (.mk true) (Subsingleton.elim _ _)
  have hfac : ordinary.iCycles.val.app (op overlap)
      (ordinary.toCycles.val.app (op overlap) s) = ordinary.f.val.app (op overlap) s :=
    congrArg (fun k : pairs ⟶ pairs ↦ k.val.app (op overlap) s) ordinary.toCycles_i
  have hr := (congrArg (ordinary.iCycles.val.app (op overlap)) h).symm.trans hfac
  refine (congrArg (fun t : pairs.val.obj (op overlap) ↦ (t center).1) hr).trans ?_
  have ha : (a : space) ∈ leftOpen := by change a ≠ b; decide
  have hn : (a : space) ∉ rightOpen := fun h' ↦ h' rfl
  change ((if (a : space) ∈ leftOpen then 2 else 3) -
      (if (a : space) ∈ rightOpen then 2 else 3) : ℤ) +
    ((if (a : space) ∈ leftOpen then 2 else 3) -
      (if (a : space) ∈ rightOpen then 2 else 3) : ℤ) = -2
  simp [ha, hn]

/-- Gluing the two cycles' classes yields a global section whose restrictions agree with
an independent native quotient calculation on each of the proper opens. -/
example : ∃ s : ordinary.homology.val.obj (op whole),
    ∀ side : Bool, ordinary.homology.val.map (intoWhole side).op s =
      ordinary.homologyπ.val.app (op (branch side)) (baseCycle (intoWhole side)) := by
  obtain ⟨s, hs, _⟩ := ModuleObj.existsUnique_homologySection_of_local_boundaries
    site ringSheaf ordinary cover covering (fun {_} i hi ↦ family i hi) (by
      intro V W X j k i l hi hl hjk
      refine ⟨⊤, site.top_mem _, ?_⟩
      intro Y m _
      let t := restrictPairs j (seed V) - restrictPairs k (seed W)
      exact ⟨pairs.val.map m.op t,
        (PresheafOfModules.naturality_apply ordinary.toCycles.val m.op t).trans
          (congrArg (ordinary.cycles.val.map m.op) (overlap_boundary j k hi hl hjk))⟩)
  refine ⟨s, fun side ↦ ?_⟩
  let V := branch side
  let i := intoWhole side
  have h := hs i (.mk side)
  change ordinary.homology.val.map i.op s = ordinary.homologyπ.val.app (op V)
    (baseCycle i + ordinary.toCycles.val.app (op V) (seed V)) at h
  have hz : ordinary.homologyπ.val.app (op V)
      (ordinary.toCycles.val.app (op V) (seed V)) = 0 :=
    congrArg (fun k : pairs ⟶ ordinary.homology ↦ k.val.app (op V) (seed V))
      ordinary.toCycles_comp_homologyπ
  exact h.trans ((map_add (ordinary.homologyπ.val.app (op V)).hom _ _).trans
    ((congrArg (_ + ·) hz).trans (add_zero _)))

end InternalModuleHomologyGluingTests
