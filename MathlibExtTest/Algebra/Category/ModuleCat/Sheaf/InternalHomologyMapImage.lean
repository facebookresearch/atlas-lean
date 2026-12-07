/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalHomologyMapImage
import MathlibExtTest.CategoryTheory.Sites.InternalCommRingEquivalenceTests
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Sites.PreservesSheafification

/-!
On the proper singleton of the Sierpiński site, a chain map doubles the first middle
coordinate and kills the second. The target boundary map triples the first coordinate.
The class of `(1,0)` is in the image but any comparison at the retained point needs a
nonzero boundary correction. The class of `(0,1)` is not in the image.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped CategoryTheory.InternalSheafAlgebra

namespace InternalHomologyMapImageTests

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

private abbrev doubled : pairs ⟶ pairs := keep true + keep true
private abbrev tripled : pairs ⟶ pairs := doubled + keep true

private def K : ShortComplex (SheafOfModules.{0} coefficients) :=
  ShortComplex.mk (0 : pairs ⟶ pairs) (0 : pairs ⟶ pairs) zero_comp

private def L : ShortComplex (SheafOfModules.{0} coefficients) :=
  ShortComplex.mk tripled (0 : pairs ⟶ pairs) comp_zero

private def φ : K ⟶ L where
  τ₁ := 0
  τ₂ := doubled
  τ₃ := 0
  comm₁₂ := by change (0 : pairs ⟶ pairs) ≫ doubled = 0 ≫ tripled; simp
  comm₂₃ := by change (0 : pairs ⟶ pairs) ≫ 0 = doubled ≫ 0; simp

private abbrev H := ShortComplex.homologyMap φ
private abbrev Z := ShortComplex.cyclesMap φ

private def sourceSection : pairs.val.obj onePoint := fun _ ↦ ((2 : ℤ), 0)
private def targetSection : pairs.val.obj onePoint := fun _ ↦ ((1 : ℤ), 0)
private def excludedSection : pairs.val.obj onePoint := fun _ ↦ ((0 : ℤ), 1)

private def u : K.cycles.val.obj onePoint := (K.cyclesIsoX₂ rfl).inv.val.app onePoint sourceSection
private def t : L.cycles.val.obj onePoint := (L.cyclesIsoX₂ rfl).inv.val.app onePoint targetSection
private def bad : L.cycles.val.obj onePoint :=
  (L.cyclesIsoX₂ rfl).inv.val.app onePoint excludedSection
private abbrev s := L.homologyπ.val.app onePoint t

private theorem u_read : K.iCycles.val.app onePoint u = sourceSection :=
  congrArg (fun m : pairs ⟶ pairs ↦ m.val.app onePoint sourceSection)
    (K.cyclesIsoX₂ rfl).inv_hom_id

private theorem t_read : L.iCycles.val.app onePoint t = targetSection :=
  congrArg (fun m : pairs ⟶ pairs ↦ m.val.app onePoint targetSection)
    (L.cyclesIsoX₂ rfl).inv_hom_id

private theorem image_cycle_eq :
    Z.val.app onePoint u - t = L.toCycles.val.app onePoint targetSection := by
  let ev := SheafOfModules.evaluation coefficients onePoint
  apply (ev.mapIso (L.cyclesIsoX₂ rfl)).toLinearEquiv.injective
  change L.iCycles.val.app onePoint (Z.val.app onePoint u - t) = _
  rw [map_sub (L.iCycles.val.app onePoint).hom, t_read]
  have hu : L.iCycles.val.app onePoint (Z.val.app onePoint u) =
      doubled.val.app onePoint sourceSection :=
    (congrArg (fun m : K.cycles ⟶ pairs ↦ m.val.app onePoint u)
      (ShortComplex.cyclesMap_i φ)).trans (congrArg (doubled.val.app onePoint) u_read)
  exact (congrArg (· - targetSection) hu).trans
    ((show doubled.val.app onePoint sourceSection - targetSection =
      tripled.val.app onePoint targetSection from rfl).trans
      (congrArg (fun m : pairs ⟶ pairs ↦ m.val.app onePoint targetSection) L.toCycles_i).symm)

private theorem belongs : ∃ z : (image H).val.obj onePoint, (image.ι H).val.app onePoint z = s := by
  let v := K.homologyπ.val.app onePoint u
  have hboundary : L.homologyπ.val.app onePoint (Z.val.app onePoint u - t) = 0 :=
    (congrArg (L.homologyπ.val.app onePoint) image_cycle_eq).trans
      (congrArg (fun m : pairs ⟶ L.homology ↦ m.val.app onePoint targetSection)
        L.toCycles_comp_homologyπ)
  have he := sub_eq_zero.mp ((map_sub (L.homologyπ.val.app onePoint).hom _ _).symm.trans hboundary)
  refine ⟨(factorThruImage H).val.app onePoint v, ?_⟩
  exact (congrArg (fun m : K.homology ⟶ L.homology ↦ m.val.app onePoint v) (image.fac H)).trans
    ((congrArg (fun m : K.cycles ⟶ L.homology ↦ m.val.app onePoint u)
      (ShortComplex.homologyπ_naturality φ)).trans he)

private def chosen {V : Opens space} (i : V ⟶ singleton) (_ : (⊤ : Sieve singleton) i) :
    L.cycles.val.obj (op V) := L.cycles.val.map i.op t

/-- Consume both actual witnesses supplied on the proper singleton. The boundary witness
is nonzero: its first coordinate times three equals one minus an even number. -/
example : ∃ (V X : Opens space) (i : V ⟶ singleton) (j : X ⟶ V) (x : X)
    (c : K.cycles.val.obj (op V)) (b : pairs.val.obj (op X)),
    L.toCycles.val.app (op X) b = L.cycles.val.map j.op
      (chosen i trivial - Z.val.app (op V) c) ∧ (b x).1 ≠ 0 := by
  obtain ⟨D, hD, hDS, hlocal⟩ := (ModuleObj.homologyMap_image_iff_local_cycles
    site ringSheaf φ s ⊤ (site.top_mem _) (fun {_} i hi ↦ chosen i hi)
      (fun {_} i _ ↦ PresheafOfModules.naturality_apply L.homologyπ.val i.op t)).1 belongs
  let p : space := (0 : Fin 2)
  have hp : p ∈ singleton := rfl
  obtain ⟨V, i, hi, hpV⟩ := (Opens.mem_grothendieckTopology space).mp hD p hp
  obtain ⟨c, B, hB, hb⟩ := hlocal i hi
  obtain ⟨X, j, hj, hpX⟩ := (Opens.mem_grothendieckTopology space).mp hB p hpV
  obtain ⟨b, hboundary⟩ := hb j hj
  let x : X := ⟨p, hpX⟩
  let y : V := ⟨p, hpV⟩
  let inc := L.iCycles.val
  let ac : L.cycles.val.obj (op V) := chosen i (hDS _ hi)
  let bc : L.cycles.val.obj (op V) := Z.val.app (op V) c
  have ha : inc.app (op V) ac = pairs.val.map i.op targetSection :=
    (PresheafOfModules.naturality_apply inc i.op t).trans
      (congrArg (fun w : pairs.val.obj onePoint ↦ pairs.val.map i.op w) t_read)
  have hc : inc.app (op V) bc = doubled.val.app (op V) (K.iCycles.val.app (op V) c) :=
    congrArg (fun m : K.cycles ⟶ pairs ↦ m.val.app (op V) c) (ShortComplex.cyclesMap_i φ)
  have hm : tripled.val.app (op X) b = pairs.val.map j.op
      (inc.app (op V) ac - inc.app (op V) bc) :=
    (congrArg (fun m : pairs ⟶ pairs ↦ m.val.app (op X) b) L.toCycles_i).symm.trans
      ((congrArg (inc.app (op X)) hboundary).trans
        ((PresheafOfModules.naturality_apply inc j.op (ac - bc)).trans
          (congrArg (pairs.val.map j.op) (map_sub (inc.app (op V)).hom ac bc))))
  have he := congrArg (fun w : pairs.val.obj (op X) ↦ (w x).1) hm
  have ha' := congrArg (fun w : pairs.val.obj (op V) ↦ (w y).1) ha
  have hc' := congrArg (fun w : pairs.val.obj (op V) ↦ (w y).1) hc
  let n := (K.iCycles.val.app (op V) c y).1
  change (inc.app (op V) ac y).1 = 1 at ha'
  change (inc.app (op V) bc y).1 = n + n at hc'
  change (b x).1 + (b x).1 + (b x).1 =
    (inc.app (op V) ac y).1 - (inc.app (op V) bc y).1 at he
  refine ⟨V, X, i, j, x, c, b, hboundary, ?_⟩
  omega

private theorem tripled_kills_second : tripled ≫ keep false = 0 := by
  simp only [tripled, doubled, Preadditive.add_comp, killed, add_zero]

private def secondOnHomology : L.homology ⟶ pairs :=
  L.descHomology (L.iCycles ≫ keep false) (by
    let k : L.X₂ ⟶ pairs := keep false
    change L.toCycles ≫ L.iCycles ≫ k = 0
    rw [← Category.assoc, L.toCycles_i]
    exact tripled_kills_second)

/-- The separate class with nonzero second coordinate cannot lie in the native image.
The second-coordinate map descends through target homology and annihilates the image. -/
example : ¬ ∃ z : (image H).val.obj onePoint,
    (image.ι H).val.app onePoint z = L.homologyπ.val.app onePoint bad := by
  have hdesc : L.homologyπ ≫ secondOnHomology = L.iCycles ≫ keep false :=
    L.π_descHomology _ _
  have hH : H ≫ secondOnHomology = 0 := by
    apply (cancel_epi K.homologyπ).1
    rw [← Category.assoc, ShortComplex.homologyπ_naturality, Category.assoc, hdesc]
    let k : L.X₂ ⟶ pairs := keep false
    change Z ≫ L.iCycles ≫ k = _
    have hk : φ.τ₂ ≫ k = 0 := by
      change doubled ≫ keep false = 0
      simp only [doubled, Preadditive.add_comp, killed, add_zero]
    rw [← Category.assoc, ShortComplex.cyclesMap_i, Category.assoc, hk, comp_zero, comp_zero]
  have hi : image.ι H ≫ secondOnHomology = 0 := by
    apply (cancel_epi (factorThruImage H)).1
    rw [← Category.assoc, image.fac, hH, comp_zero]
  rintro ⟨z, hz⟩
  have hzero : secondOnHomology.val.app onePoint (L.homologyπ.val.app onePoint bad) = 0 :=
    (congrArg (secondOnHomology.val.app onePoint) hz).symm.trans
      (congrArg (fun m : image H ⟶ pairs ↦ m.val.app onePoint z) hi)
  have hbad : L.iCycles.val.app onePoint bad = excludedSection :=
    congrArg (fun m : pairs ⟶ pairs ↦ m.val.app onePoint excludedSection)
      (L.cyclesIsoX₂ rfl).inv_hom_id
  have hread := (congrArg (fun m : L.cycles ⟶ pairs ↦ m.val.app onePoint bad) hdesc).trans
    (congrArg ((keep false).val.app onePoint) hbad)
  let a : singleton := ⟨(0 : Fin 2), rfl⟩
  have h := congrArg (fun z : pairs.val.obj onePoint ↦ (z a).2) (hread.symm.trans hzero)
  exact one_ne_zero h

private def reverseSourceSection : pairs.val.obj onePoint := fun _ ↦ ((1 : ℤ), 0)
private def reverseTargetSection : pairs.val.obj onePoint := fun _ ↦ ((5 : ℤ), 0)
private def reverseBoundary : pairs.val.obj onePoint := fun _ ↦ ((1 : ℤ), 7)
private def reverseSource : K.cycles.val.obj onePoint :=
  (K.cyclesIsoX₂ rfl).inv.val.app onePoint reverseSourceSection
private def reverseTarget : L.cycles.val.obj onePoint :=
  (L.cyclesIsoX₂ rfl).inv.val.app onePoint reverseTargetSection

/-- A prescribed source cycle gives `2` on the proper singleton. The target cycle gives `5`,
so the correction is the boundary of `(1,7)`, not the zero boundary. The resulting image
section includes to the class of the image of the prescribed source cycle. -/
example : ∃ z : (image H).val.obj onePoint,
    (image.ι H).val.app onePoint z = L.homologyπ.val.app onePoint reverseTarget ∧
    (image.ι H).val.app onePoint z =
      H.val.app onePoint (K.homologyπ.val.app onePoint reverseSource) ∧
    (L.f.val.app onePoint reverseBoundary ⟨(0 : Fin 2), rfl⟩).1 = 3 := by
  let inc := L.iCycles.val.app onePoint
  have ht : inc reverseTarget = reverseTargetSection :=
    congrArg (fun m : pairs ⟶ pairs ↦ m.val.app onePoint reverseTargetSection)
      (L.cyclesIsoX₂ rfl).inv_hom_id
  have hc : K.iCycles.val.app onePoint reverseSource = reverseSourceSection :=
    congrArg (fun m : pairs ⟶ pairs ↦ m.val.app onePoint reverseSourceSection)
      (K.cyclesIsoX₂ rfl).inv_hom_id
  have hm : inc (Z.val.app onePoint reverseSource) =
      doubled.val.app onePoint reverseSourceSection :=
    (congrArg (fun m : K.cycles ⟶ pairs ↦ m.val.app onePoint reverseSource)
      (ShortComplex.cyclesMap_i φ)).trans (congrArg (doubled.val.app onePoint) hc)
  have hdiff : L.toCycles.val.app onePoint reverseBoundary =
      reverseTarget - Z.val.app onePoint reverseSource := by
    let ev := SheafOfModules.evaluation coefficients onePoint
    apply (ev.mapIso (L.cyclesIsoX₂ rfl)).toLinearEquiv.injective
    change inc (L.toCycles.val.app onePoint reverseBoundary) = inc _
    exact (congrArg (fun m : pairs ⟶ pairs ↦ m.val.app onePoint reverseBoundary) L.toCycles_i).trans
      ((show tripled.val.app onePoint reverseBoundary =
        reverseTargetSection - doubled.val.app onePoint reverseSourceSection from rfl).trans
        ((congrArg₂ (· - ·) ht hm).symm.trans (map_sub inc.hom _ _).symm))
  let i₀ : singleton ⟶ (⊤ : Opens space) := homOfLE le_top
  let D : Sieve singleton := (⊤ : Sieve (⊤ : Opens space)).pullback i₀
  let c := L.homologyπ.val.app onePoint reverseTarget
  obtain ⟨z, hz⟩ := (ModuleObj.homologyMap_image_iff_local_cycles site ringSheaf φ c ⊤
    (site.top_mem _) (fun {_} i _ ↦ L.cycles.val.map i.op reverseTarget)
    (fun {_} i _ ↦ PresheafOfModules.naturality_apply L.homologyπ.val i.op reverseTarget)).2 (by
      refine ⟨D, site.pullback_stable i₀ (site.top_mem _), le_top, ?_⟩
      intro V i _
      refine ⟨K.cycles.val.map i.op reverseSource, ⊤, site.top_mem _, ?_⟩
      intro W j _
      let d : L.cycles.val.obj onePoint := reverseTarget - Z.val.app onePoint reverseSource
      let tV : L.cycles.val.obj (op V) := L.cycles.val.map i.op reverseTarget
      have hr : L.cycles.val.map i.op d = tV -
          Z.val.app (op V) (K.cycles.val.map i.op reverseSource) :=
        (map_sub (L.cycles.val.map i.op).hom _ _).trans
          (congrArg (tV - ·) (PresheafOfModules.naturality_apply Z.val i.op reverseSource).symm)
      refine ⟨pairs.val.map j.op (pairs.val.map i.op reverseBoundary), ?_⟩
      exact (PresheafOfModules.naturality_apply L.toCycles.val j.op _).trans
        (congrArg (L.cycles.val.map j.op)
          ((PresheafOfModules.naturality_apply L.toCycles.val i.op reverseBoundary).trans
            ((congrArg (L.cycles.val.map i.op) hdiff).trans hr))))
  have hzero : L.homologyπ.val.app onePoint
      (reverseTarget - Z.val.app onePoint reverseSource) = 0 :=
    (congrArg (L.homologyπ.val.app onePoint) hdiff.symm).trans
      (congrArg (fun m : pairs ⟶ L.homology ↦ m.val.app onePoint reverseBoundary)
        L.toCycles_comp_homologyπ)
  have hclass := sub_eq_zero.mp
    ((map_sub (L.homologyπ.val.app onePoint).hom _ _).symm.trans hzero)
  have hmap : L.homologyπ.val.app onePoint (Z.val.app onePoint reverseSource) =
      H.val.app onePoint (K.homologyπ.val.app onePoint reverseSource) :=
    (congrArg (fun m : K.cycles ⟶ L.homology ↦ m.val.app onePoint reverseSource)
      (ShortComplex.homologyπ_naturality φ)).symm
  change (image.ι H).val.app onePoint z = L.homologyπ.val.app onePoint reverseTarget at hz
  exact ⟨z, hz, hz.trans (hclass.trans hmap), rfl⟩

end InternalHomologyMapImageTests
