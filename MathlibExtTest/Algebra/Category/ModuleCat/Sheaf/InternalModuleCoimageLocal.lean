/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.Sheaf.InternalModuleCoimageLocal
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.SheafOfFunctions
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# A coimage section without a global source representative

Two copies of the point over `c` give two source coordinates. The map uses the first
coordinate at both `a` and `b`, and kills the second. The indicator `(1,0)` has a global
coimage class but no global representative. At either side a nonzero kernel section can
change a representative without changing its class.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped CategoryTheory.InternalSheafAlgebra

namespace InternalModuleCoimageLocalTests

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

private def tip : TopCat := @TopCat.of Bool ⊥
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
          ⟨false, commonPoint W.unop t.2⟩)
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

private theorem indicator_zero : (cokernel.π f).val.app (op whole) (leftIndicator whole) = 0 := by
  let F := (ModuleObj.moduleSheafEquivalence site scalarSheaf).inverse
  let A := (PresheafOfModules.sheafification (𝟙 R.obj)).obj (cokernel f.val)
  let e := F.preimageIso (ModuleObj.internalSheafifiedCokernelIso site scalarSheaf f)
  have he : F.map e.hom = (ModuleObj.internalSheafifiedCokernelIso site scalarSheaf f).hom :=
    F.map_preimage _
  have h : F.map (cokernel.π f ≫ e.hom) =
      ModuleObj.internalSheafifiedCokernelπ site scalarSheaf f :=
    (F.map_comp _ _).trans ((congrArg (F.map (cokernel.π f) ≫ ·) he).trans
      (ModuleObj.internalSheafifiedCokernelIso_π site scalarSheaf f))
  have hzero := (ModuleObj.internalSheafifiedCokernelπ_eq_zero_iff_imageSieve_mem
    site scalarSheaf f whole (leftIndicator whole)).2 (by
      refine site.superset_covering ((Sieve.generate_le_iff _ _).2 ?_) covering
      intro V i hi
      cases hi with
      | mk side => exact indicator_locally_in_range side)
  let ev := SheafOfModules.evaluation R (op whole)
  apply (ev.mapIso e).toLinearEquiv.injective
  have hr := congrArg (fun k : F.obj target ⟶ F.obj A ↦
    k.hom.hom.app (op whole) (leftIndicator whole)) h
  exact hr.trans (hzero.trans (map_zero (ev.mapIso e).toLinearEquiv).symm)

attribute [local instance] ModuleCat.hasKernels_moduleCat

private def nativeKernelSection {M N : SheafOfModules.{0} R} {g : M ⟶ N}
    (U : Opens space) (s : M.val.obj (op U)) (hs : g.val.app (op U) s = 0) :
    {t : (kernel g).val.obj (op U) // (kernel.ι g).val.app (op U) t = s} := by
  let ev := SheafOfModules.evaluation R (op U)
  letI : ev.PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  let e := PreservesKernel.iso ev g ≪≫ ModuleCat.kernelIsoKer (ev.map g)
  let t : (ev.map g).hom.ker := ⟨s, LinearMap.mem_ker.mpr hs⟩
  have h : e.inv ≫ ev.map (kernel.ι g) = ModuleCat.ofHom (ev.map g).hom.ker.subtype := by
    simp only [e, Iso.trans_inv, Category.assoc, PreservesKernel.iso_inv_ι,
      ModuleCat.kernelIsoKer_inv_kernel_ι]
  exact ⟨e.inv t, congrArg (fun k : _ ⟶ ev.obj M ↦ k t) h⟩

private abbrev F := (ModuleObj.moduleSheafEquivalence site scalarSheaf).inverse
private abbrev π := F.map (Abelian.coimage.π f)
private abbrev comparison := Abelian.coimageIsoImage f
private abbrev toTarget := comparison.hom ≫ Abelian.image.ι f
private abbrev globalImage := nativeKernelSection whole (leftIndicator whole) indicator_zero
private def global : (Abelian.coimage f).val.obj (op whole) :=
  comparison.inv.val.app (op whole) globalImage.val

private theorem global_readback : toTarget.val.app (op whole) global = leftIndicator whole := by
  have h : comparison.inv ≫ toTarget = Abelian.image.ι f := Iso.inv_hom_id_assoc comparison _
  exact (congrArg (fun k : Abelian.image f ⟶ target ↦ k.val.app (op whole) globalImage.val) h).trans
    globalImage.property

private theorem class_natural_readback {V : Opens space} (i : V ⟶ whole)
    (s : source.val.obj (op V))
    (h : π.hom.hom.app (op V) s = (Abelian.coimage f).val.map i.op global) :
    f.val.app (op V) s = target.val.map i.op (leftIndicator whole) := by
  have hπ := ModuleObj.internalCoimageπ_image_readback site scalarSheaf f (op V) s
  change toTarget.val.app (op V) (π.hom.hom.app (op V) s) = f.val.app (op V) s at hπ
  exact hπ.symm.trans ((congrArg (toTarget.val.app (op V)) h).trans
    ((PresheafOfModules.naturality_apply toTarget.val i.op global).trans
      (congrArg (fun z : target.val.obj (op whole) ↦ target.val.map i.op z) global_readback)))

/-- The actual coimage section has no global representative, even though its local
representatives recover the prescribed integer at each of the two side points. -/
example : (¬ ∃ s : source.val.obj (op whole), π.hom.hom.app (op whole) s = global) ∧
    ∀ side : Bool, ∃ (V : Opens space) (i : V ⟶ whole)
      (hV : (if side then b else a) ∈ V) (s : source.val.obj (op V)),
      π.hom.hom.app (op V) s = (Abelian.coimage f).val.map i.op global ∧
      s ⟨false, commonPoint V hV⟩ = (if side then 0 else 1) := by
  constructor
  · rintro ⟨s, hs⟩
    have hπ := ModuleObj.internalCoimageπ_image_readback site scalarSheaf f (op whole) s
    change toTarget.val.app (op whole) (π.hom.hom.app (op whole) s) = _ at hπ
    exact indicator_not_in_range ⟨s, hπ.symm.trans
      ((congrArg (toTarget.val.app (op whole)) hs).trans global_readback)⟩
  · intro side
    obtain ⟨K, hK, hlift⟩ := ModuleObj.internalCoimageπ_exists_local_sections
      site scalarSheaf f whole global
    let p : space := if side then b else a
    obtain ⟨V, i, hi, hV⟩ := (Opens.mem_grothendieckTopology space).mp hK p (Set.mem_univ p)
    obtain ⟨s, hs⟩ := hlift i hi
    refine ⟨V, i, hV, s, hs, ?_⟩
    let x : SidesOver V := ⟨side, hV⟩
    exact congrArg (fun z : target.val.obj (op V) ↦ z x) (class_natural_readback i s hs)

/-- The ignored source coordinate gives two different sections of the left open with the
same actual coimage class. Their difference comes from a nonzero section of the native kernel. -/
example : ∃ (s t : source.val.obj (op leftOpen)) (k : (kernel f).val.obj (op leftOpen)),
    s ≠ t ∧ k ≠ 0 ∧ (kernel.ι f).val.app (op leftOpen) k = s - t ∧
      π.hom.hom.app (op leftOpen) s = π.hom.hom.app (op leftOpen) t := by
  let s : source.val.obj (op leftOpen) := fun x : TipOver leftOpen ↦
    if (show Bool from x.val) then 1 else 0
  let x : TipOver leftOpen := ⟨true, by change c ≠ b; decide⟩
  have hs : s ≠ 0 := fun h ↦ one_ne_zero
    (congrArg (fun z : source.val.obj (op leftOpen) ↦ z x) h)
  have hf : f.val.app (op leftOpen) s = 0 := by
    funext z
    rfl
  obtain ⟨k, hk⟩ := nativeKernelSection leftOpen s hf
  have hn : k ≠ 0 := by
    intro h
    rw [h] at hk
    exact hs (hk.symm.trans (map_zero ((kernel.ι f).val.app (op leftOpen)).hom))
  refine ⟨s, 0, k, hs, hn, hk.trans (sub_zero s).symm, ?_⟩
  apply (ModuleObj.internalCoimageπ_eq_iff_local_kernel site scalarSheaf f leftOpen s 0).2
  refine ⟨⊤, site.top_mem _, ?_⟩
  intro W i _
  exact ⟨(kernel f).val.map i.op k,
    (PresheafOfModules.naturality_apply (kernel.ι f).val i.op k).trans
      (congrArg (fun z : source.val.obj (op leftOpen) ↦ source.val.map i.op z)
        (hk.trans (sub_zero s).symm))⟩

/-- The actual representatives on arrows retaining the two side points read `1` and `0` by
native coimage factorization. The same factorization excludes a global representative. -/
example : (¬ ∃ s : source.val.obj (op whole), π.hom.hom.app (op whole) s = global) ∧
    ∀ side : Bool, ∃ (V : Opens space) (i : V ⟶ whole)
      (hV : (if side then b else a) ∈ V) (s : source.val.obj (op V)),
      π.hom.hom.app (op V) s = (Abelian.coimage f).val.map i.op global ∧
      s ⟨false, commonPoint V hV⟩ = (if side then 0 else 1) := by
  have hfac (U : Opens space) (s : source.val.obj (op U)) :
      toTarget.val.app (op U) (π.hom.hom.app (op U) s) = f.val.app (op U) s :=
    congrArg (fun k : source ⟶ target ↦ k.val.app (op U) s)
      (Abelian.coimage_image_factorisation f)
  constructor
  · rintro ⟨s, hs⟩
    have h := (hfac whole s).symm.trans
      ((congrArg (toTarget.val.app (op whole)) hs).trans global_readback)
    exact indicator_not_in_range ⟨s, h⟩
  · obtain ⟨K, hK, hlift⟩ := ModuleObj.internalCoimageπ_exists_local_sections
      site scalarSheaf f whole global
    intro side
    let p : space := if side then b else a
    obtain ⟨V, i, hi, hV⟩ := (Opens.mem_grothendieckTopology space).mp hK p (Set.mem_univ p)
    obtain ⟨s, hs⟩ := hlift i hi
    refine ⟨V, i, hV, s, hs, ?_⟩
    have hrestrict : toTarget.val.app (op V) ((Abelian.coimage f).val.map i.op global) =
        target.val.map i.op (leftIndicator whole) :=
      (PresheafOfModules.naturality_apply toTarget.val i.op global).trans
        (congrArg (fun z : target.val.obj (op whole) ↦ target.val.map i.op z) global_readback)
    have happ : f.val.app (op V) s = target.val.map i.op (leftIndicator whole) :=
      (hfac V s).symm.trans ((congrArg (toTarget.val.app (op V)) hs).trans hrestrict)
    let x : SidesOver V := ⟨side, hV⟩
    have hmap : (f.val.app (op V) s) x = s ⟨false, commonPoint V hV⟩ := rfl
    have hindicator : (target.val.map i.op (leftIndicator whole)) x =
        (if side then 0 else 1) := rfl
    exact hmap.symm.trans ((congrArg (fun z : target.val.obj (op V) ↦ z x) happ).trans
      hindicator)

end InternalModuleCoimageLocalTests
