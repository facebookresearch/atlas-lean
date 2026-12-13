/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.AxisPowerTorus
public import MathlibExt.AlgebraicTopology.EilenbergSteenrod.MayerVietorisExact
public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.IntegralGroups
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-! # Singular homology of the two coordinate circles in a torus -/
noncomputable section
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology TopPair Topology
open scoped unitInterval
namespace AxisPowerTorus
local notation "axes" => CyclicWedgeCover.base (0 : UnitAddCircle)

-- A punctured circle has a single interval coordinate around zero. Scale that
-- coordinate to contract each open piece into the other, uncut, coordinate circle.
private def cut := AddCircle.openPartialHomeomorphCoe (1:ℝ) (-1/2)
private def arc := cut.target
private def chart : Ioo (-1/2 : ℝ) (-1/2+1) ≃ₜ arc := cut.toHomeomorphSourceTarget
private lemma zero_mem : (0 : UnitAddCircle) ∈ arc := by
  have inner : (0:ℝ) ∈ Ioo (-1/2 : ℝ) (-1/2+1) := by norm_num
  exact cut.map_source inner

private def intervalH (s : I) (u : Ioo (-1 / 2 : ℝ) (-1 / 2 + 1)) : Ioo (-1 / 2 : ℝ) (-1 / 2 + 1) :=
  ⟨s.val*u.val, by
    have h :=
      u.2; constructor <;> nlinarith [s.2.1, s.2.2, h.1, h.2, mul_nonneg s.2.1
      (le_of_lt h.1 |> sub_nonneg.mpr), mul_nonneg s.2.1 (sub_nonneg.mpr h.2.le)]⟩
private def squeeze (s : I) (u : arc) := chart (intervalH s (chart.symm u))
private lemma squeeze0 (u : arc) : (squeeze 0 u).val = 0 := by
  change (((0:ℝ)*_ : ℝ) : UnitAddCircle) = 0; rw [zero_mul]; rfl
private lemma squeeze1 (u : arc) : squeeze 1 u = u := by
  unfold squeeze; rw [show intervalH 1 (chart.symm u) = chart.symm u from Subtype.ext (one_mul _)]
  simp
private lemma squeezeFix (s : I) (u : arc) (h : u.val = 0) : (squeeze s u).val = 0 := by
  let o : Ioo (-1 / 2 : ℝ) (-1 / 2 + 1) := ⟨0, by norm_num⟩
  have eq : chart o = u := Subtype.ext h.symm
  rw [← eq]; unfold squeeze; rw [Homeomorph.symm_apply_apply]
  change (((s.val*0:ℝ) : UnitAddCircle)) = 0; rw [mul_zero]; rfl
private lemma continuous_squeeze : Continuous (fun p : I × arc ↦ squeeze p.1 p.2) := by
  unfold squeeze intervalH; fun_prop

private def piece (b : Bool) : Set axes := {z | (if b then z.val.1 else z.val.2) ∈ arc}
private lemma open_piece (b : Bool) : IsOpen (piece b) := by
  have h := cut.open_target
  cases b
  · exact h.preimage (continuous_snd.comp continuous_subtype_val)
  · exact h.preimage (continuous_fst.comp continuous_subtype_val)
private def coverAxes : OrderedTwoSetCover where
  X := TopCat.of axes
  left := piece false
  right := piece true
  interior_cover := by
    rw [(open_piece false).interior_eq, (open_piece true).interior_eq]
    intro z _; rcases z.2.symm with h | h
    · left; change z.val.2 ∈ arc; rw [h]; exact zero_mem
    · right; change z.val.1 ∈ arc; rw [h]; exact zero_mem

public def axis (b : Bool) : C(UnitAddCircle, axes) :=
  if b then
    ⟨CyclicWedgeCover.baseAttachment 0, (continuous_const.prodMk continuous_id).subtype_mk _⟩
  else ⟨CyclicWedgeCover.baseCircle 0, (continuous_id.prodMk continuous_const).subtype_mk _⟩
public theorem axis_false (x : UnitAddCircle) : (axis false x).val = (x, 0) := by unfold axis; rfl
public theorem axis_true (x : UnitAddCircle) : (axis true x).val = (0, x) := by unfold axis; rfl
private def keep (b : Bool) : C(piece b, UnitAddCircle) :=
  if b then ⟨fun z ↦ z.val.val.2, by fun_prop⟩ else ⟨fun z ↦ z.val.val.1, by fun_prop⟩
private def sectionMap (b : Bool) : C(UnitAddCircle, piece b) :=
  ⟨fun z ↦ ⟨axis b z, by cases b <;> exact zero_mem⟩, by fun_prop⟩
private def entry (b : Bool) (z : axes) : UnitAddCircle := if b then z.val.1 else z.val.2
private def small (b : Bool) (z : piece b) : arc := ⟨entry b z.val, z.2⟩
private lemma cont_small (b : Bool) : Continuous (small b) := by
  cases b <;> unfold small entry <;> simp only
    [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
private def shrinkPiece (b : Bool) (s : I) (z : piece b) : piece b := by
  let a := squeeze s (small b z)
  cases b
  · refine ⟨⟨(z.val.val.1, a.val), z.val.2.imp id (fun h ↦ squeezeFix s _ h)⟩, a.2⟩
  · refine ⟨⟨(a.val, z.val.val.2), z.val.2.imp (fun h ↦ squeezeFix s _ h) id⟩, a.2⟩
private lemma cont_shrink (b : Bool) : Continuous
    (fun p : I × piece b ↦ shrinkPiece b p.1 p.2) := by
  have ha := continuous_squeeze.comp (continuous_fst.prodMk ((cont_small b).comp continuous_snd))
  cases b <;> apply Continuous.subtype_mk <;> apply Continuous.subtype_mk
  · exact (continuous_fst.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd))).prodMk (continuous_subtype_val.comp ha)
  · exact (continuous_subtype_val.comp ha).prodMk (continuous_snd.comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
private def circlePiece (b : Bool) : ContinuousMap.HomotopyEquiv UnitAddCircle (piece b) where
  toFun := sectionMap b
  invFun := keep b
  left_inv := by cases b <;> exact ⟨ContinuousMap.Homotopy.refl _⟩
  right_inv := ⟨{toFun := fun p ↦ shrinkPiece b p.1 p.2
                 continuous_toFun := cont_shrink b
                 map_zero_left := fun z ↦ by cases b <;> apply Subtype.ext <;> apply Subtype.ext
                                             · exact Prod.ext rfl (squeeze0 _)
                                             · exact Prod.ext (squeeze0 _) rfl
                 map_one_left := fun z ↦ by cases b <;> apply Subtype.ext <;> apply Subtype.ext
                                            · exact Prod.ext rfl (congrArg Subtype.val (squeeze1 _))
                                            · exact Prod.ext (congrArg Subtype.val
                                                (squeeze1 _)) rfl}⟩
private def interMove (s : I) (z : ↥(piece false ∩ piece true)) : ↥(piece false ∩ piece true) := by
  let x : arc := ⟨z.val.val.1, z.2.2⟩; let y : arc := ⟨z.val.val.2, z.2.1⟩
  let a := squeeze s x; let b := squeeze s y
  exact ⟨⟨(a.val, b.val), z.val.2.imp (fun h ↦ squeezeFix s x h)
    (fun h ↦ squeezeFix s y h)⟩, b.2, a.2⟩
private theorem inter_contract : ContractibleSpace ↥(piece false ∩ piece true) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨⟨(0, 0), Or.inl rfl⟩, zero_mem, zero_mem⟩, ⟨ContinuousMap.Homotopy.symm ?_⟩⟩
  refine {toFun := fun p ↦ interMove p.1 p.2
          continuous_toFun := ?_
          map_zero_left := fun z ↦ Subtype.ext (Subtype.ext (Prod.ext (squeeze0 _) (squeeze0 _)))
          map_one_left :=
            fun z ↦ Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val (squeeze1 _))
            (congrArg Subtype.val (squeeze1 _))))}
  apply Continuous.subtype_mk; apply Continuous.subtype_mk
  let coord (k : Bool) (p : I × ↥(piece false ∩ piece true)) : piece k :=
    ⟨p.2.val, by cases k; exacts [p.2.2.1, p.2.2.2]⟩
  have cont (k : Bool) : Continuous (coord k) := by unfold coord; fun_prop
  have c (k : Bool) := continuous_subtype_val.comp (continuous_squeeze.comp
    (continuous_fst.prodMk ((cont_small k).comp (cont k))))
  exact (c true).prodMk (c false)

open OrderedTwoSetCover

-- The intersection contracts. Its inclusion into either piece is thus split mono
-- on homology even in degree zero, where its group does not vanish.
private lemma mono_inter (j : ℤ) : Mono ((singularHomologyℤTheory.obj.H j).map
    (interToLeft.app coverAxes)) := by
  let E := singularHomologyℤTheory.obj
  have : ContractibleSpace (interFunctor.obj coverAxes) := inter_contract
  obtain ⟨p, ⟨hom⟩⟩ := id_nullhomotopic (interFunctor.obj coverAxes)
  let back := TopCat.ofHom (ContinuousMap.const (leftFunctor.obj coverAxes) p)
  have h : (E.H j).map (interToLeft.app coverAxes) ≫ (E.H j).map back = 𝟙 _ := by
    rw [← Functor.map_comp, ← (E.H j).map_id]
    exact HomologyPretheory.absoluteMap_eq_of_homotopy E hom.symm j
  exact mono_of_mono_fac h
private lemma conjugate_desc {A B D A' B' D' : AddCommGrpCat.{0}}
    (a : A' ≅ A) (b : B' ≅ B) (d : D ≅ D') (f : A ⟶ D) (g : B ⟶ D)
    {f' : A' ⟶ D'} {g' : B' ⟶ D'} (old : IsIso (biprod.desc f g))
    (l : a.hom ≫ f ≫ d.hom = f') (r : b.hom ≫ g ≫ d.hom = g') : IsIso (biprod.desc f' g') := by
  let e := biprod.mapIso a b ≪≫ asIso (biprod.desc f g) ≪≫ d
  have eq : e.hom = biprod.desc f' g' := by
    change biprod.map _ _ ≫ (biprod.desc f g) ≫ d.hom = _
    apply biprod.hom_ext'
    · simpa only [biprod.inl_map_assoc, biprod.inl_desc_assoc, biprod.inl_desc] using l
    · simpa only [biprod.inr_map_assoc, biprod.inr_desc_assoc, biprod.inr_desc] using r
  rw [← eq]; exact e.isIso_hom
private lemma axis_sum_int (j : ℤ) (hj : j ≠ 0) : IsIso (biprod.desc
    ((singularHomologyℤTheory.obj.H j).map (TopCat.ofHom (axis false)))
    ((singularHomologyℤTheory.obj.H j).map (TopCat.ofHom (axis true)))) := by
  let E := singularHomologyℤTheory.obj
  let S := E.mayerVietorisSequence j coverAxes
  have : ContractibleSpace (interFunctor.obj coverAxes) := inter_contract
  have zero : S.map' 0 1 = 0 := (singularHomologyℤTheory.isZero_of_contractible j hj
    (interFunctor.obj coverAxes)).eq_of_src _ _
  have exactness := HomologyTheoryData.IsExact.exact_mayerVietorisSequence E j coverAxes
  have : Mono (S.map' 3 4) := by
    change Mono (biprod.lift _ _)
    exact @biprod.mono_lift_of_mono_left _ _ _ _ _ _ _ _ _ (mono_inter (j-1))
  have last : S.map' 2 3 = 0 := (exactness.exact 2).mono_g_iff.mp inferInstance
  have mv : IsIso ((E.mayerVietorisToUnionNatTrans j).app coverAxes) :=
    exactness.isIso_map' 0 (by decide) zero last
  let e (b : Bool) := HomologyPretheory.absoluteIsoOfHomotopyEquiv E
    (X := TopCat.of UnitAddCircle) (Y := TopCat.of (piece b)) (circlePiece b) j
  apply conjugate_desc (e false) (e true) (Iso.refl _)
    ((E.H j).map (leftToSpace.app coverAxes)) ((E.H j).map (rightToSpace.app coverAxes))
  · exact mv
  · exact (congrArg ((e false).hom ≫ ·) (Category.comp_id ((E.H j).map
      (leftToSpace.app coverAxes)))).trans
      ((E.H j).map_comp (TopCat.ofHom (sectionMap false)) (leftToSpace.app coverAxes)).symm
  · exact (congrArg ((e true).hom ≫ ·) (Category.comp_id ((E.H j).map
      (rightToSpace.app coverAxes)))).trans
      ((E.H j).map_comp (TopCat.ofHom (sectionMap true)) (rightToSpace.app coverAxes)).symm

private lemma transport {F G : TopCat.{0} ⥤ AddCommGrpCat.{0}} (e : F ≅ G) {X Y : TopCat}
    (f : X ⟶ Y) :
    e.inv.app X ≫ F.map f ≫ e.hom.app Y = G.map f := by
  rw [e.hom.naturality, ← Category.assoc]
  exact (congrArg (· ≫ G.map f) (e.app X).inv_hom_id).trans (Category.id_comp _)

/-- **The two coordinate circles give the positive-degree homology of the torus frame.**
For the union of the two coordinate circles, the sum of their two inclusion-induced maps
is an isomorphism on integral singular homology in every positive degree.

Source: Derived for the quotient in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 9(d), p. 156. -/
public theorem axes_homology (k : ℕ) (hk : 0 < k) : IsIso (biprod.desc
    (((singularHomologyFunctor.{0} AddCommGrpCat.{0} k).obj (AddCommGrpCat.of ℤ)).map
      (TopCat.ofHom (axis false)))
    (((singularHomologyFunctor.{0} AddCommGrpCat.{0} k).obj (AddCommGrpCat.of ℤ)).map
      (TopCat.ofHom (axis true)))) := by
  let e := singularHomologyNatToIntIso.{0} AddCommGrpCat.{0} (AddCommGrpCat.of ℤ) k
  let P := singularHomologyℤTheory.obj.H (k:ℤ)
  let H := (singularHomologyFunctor.{0} AddCommGrpCat.{0} k).obj (AddCommGrpCat.of ℤ)
  let f := TopCat.ofHom (axis false); let g := TopCat.ofHom (axis true)
  have old : IsIso (biprod.desc (P.map f) (P.map g)) := axis_sum_int k (by exact_mod_cast hk.ne')
  apply conjugate_desc (e.app (TopCat.of UnitAddCircle)).symm (e.app (TopCat.of UnitAddCircle)).symm
    (e.app (TopCat.of axes)) (P.map f) (P.map g) old
  · exact transport e f
  · exact transport e g

end AxisPowerTorus
end
