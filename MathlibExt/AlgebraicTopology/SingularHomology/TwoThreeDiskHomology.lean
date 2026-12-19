/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.TwoThreeDiskRows
import Mathlib.Tactic

/-! # Homology of each family of degree-two and degree-three cells -/

public noncomputable section
open Set Metric Function Topology CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DiskFamily DiskFamily.Glued
namespace TwoThreeDisks
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "S" => sphere (0 : V) 1
local notation "Z" => AddCommGrpCat.of ℤ
local notation "H" => singularHomologyℤFunctor

structure Attaching where
  attach : Bool → C(S, S)
  degree (i : Bool) : nativeDegree (attach i) = Selection.degree i

namespace Attaching
variable (a : Attaching) (t : Selection)
@[expose]
def family (j : t.Slot) : C(S, S) := a.attach j.val

private def nativeCircle : TopCat.of S ≅ TopCat.sphere.{0} 1 :=
  TopCat.isoOfHomeo Homeomorph.ulift.symm
private lemma aboveCircle (n : ℕ) (h : 2 ≤ n) : IsZero (singularHomologyℤ n (TopCat.of S)) :=
  (isZero_sphereHomology_of_ne Z 1 n (by omega) (by omega)).of_iso ((H n).mapIso nativeCircle)

def zeroIso : singularHomologyℤ 0 (TopCat.of (Glued (a.family t))) ≅ Z :=
  (baseHomologyIso (a.family t) 0 (by decide) (by decide)).symm ≪≫
    (H 0).mapIso nativeCircle ≪≫ spherePositiveH0Iso Z 1 (by decide)

lemma aboveTwo (n : ℕ) (h : 3 ≤ n) :
    IsZero (singularHomologyℤ n (TopCat.of (Glued (a.family t)))) :=
  (aboveCircle n (by omega)).of_iso (baseHomologyIso (a.family t) n (by omega) (by omega)).symm

lemma row_read (x : t.Slot →₀ ℤ) :
    circleOrientation.hom (attachingRow (a.family t) x) = t.weight x := by
  have e : circleOrientation.hom.hom.comp (attachingRow (a.family t)) = t.weight := by
    apply Finsupp.addHom_ext; intro j k
    change circleOrientation.hom (attachingRow (a.family t) (Finsupp.single j k)) = _
    rw [attachingRow_single, Selection.weight_single, family, a.degree]
  exact DFunLike.congr_fun e x

private def includeLoop : ℤ →+ singularHomologyℤ 1 (TopCat.of (Glued (a.family t))) :=
  (circleOrientation.inv ≫ (H 1).map (Glued.pair (a.family t)).map).hom

private lemma loop_kernel : (a.includeLoop t).ker = AddSubgroup.zmultiples (t.order : ℤ) := by
  ext k; change (H 1).map (Glued.pair (a.family t)).map (circleOrientation.inv k) = 0 ↔ _
  rw [baseDegreeOne_zero, ← t.degree_range]; constructor
  · rintro ⟨x, hx⟩; refine ⟨x, ?_⟩
    exact (a.row_read t x).symm.trans ((congrArg (fun u ↦ circleOrientation.hom u) hx).trans
      (ConcreteCategory.congr_hom circleOrientation.inv_hom_id k))
  · rintro ⟨x, rfl⟩; refine ⟨x, ?_⟩
    exact (ConcreteCategory.congr_hom circleOrientation.hom_inv_id _).symm.trans
      (congrArg (fun u ↦ circleOrientation.inv u) (a.row_read t x))

private lemma loop_onto : Surjective (a.includeLoop t) := by
  intro v; obtain ⟨w, hw⟩ := baseDegreeOne_surjective (a.family t) v
  refine ⟨circleOrientation.hom w, ?_⟩
  change (H 1).map (Glued.pair (a.family t)).map
    (circleOrientation.inv (circleOrientation.hom w)) = v
  exact (congrArg (fun u ↦ (H 1).map (Glued.pair (a.family t)).map u)
    (ConcreteCategory.congr_hom circleOrientation.hom_inv_id w)).trans hw

def firstIso : singularHomologyℤ 1 (TopCat.of (Glued (a.family t))) ≅
    AddCommGrpCat.of (ZMod t.order) :=
  ((QuotientAddGroup.quotientKerEquivOfSurjective (a.includeLoop t) (a.loop_onto t)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (a.loop_kernel t)).trans
      (Int.quotientZMultiplesNatEquivZMod t.order))).toAddCommGrpIso

private lemma row_ker : (attachingRow (a.family t)).ker = t.weight.ker := by
  ext x; change attachingRow (a.family t) x = 0 ↔ t.weight x = 0
  rw [← a.row_read]; exact ⟨fun h ↦ h ▸ map_zero _, fun h ↦
    (AddCommGrpCat.mono_iff_injective circleOrientation.hom).mp inferInstance
      (h.trans (map_zero _).symm)⟩

def secondKernel : singularHomologyℤ 2 (TopCat.of (Glued (a.family t))) ≃+ t.weight.ker :=
  (topKernel (a.family t) (aboveCircle 2 le_rfl)).trans (AddEquiv.addSubgroupCongr (a.row_ker t))

lemma second_read (x : singularHomologyℤ 2 (TopCat.of (Glued (a.family t)))) :
    (a.secondKernel t x).val = topCoordinates (a.family t) x := topKernel_apply ..

def secondIso : singularHomologyℤ 2 (TopCat.of (Glued (a.family .both))) ≅ Z :=
  ((a.secondKernel .both).trans Selection.relationZ).toAddCommGrpIso

lemma second_proper (h : t ≠ .both) :
    IsZero (singularHomologyℤ 2 (TopCat.of (Glued (a.family t)))) := by
  let := t.proper_kernel h
  let := (a.secondKernel t).toEquiv.subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- **The full complex has top-class disk coordinates $3k$ and $-2k$.**

In the circle complex with disks attached by maps of degrees two and three, identify
second integral homology with the integers by the sum of the two relative coordinates.
The absolute class corresponding to $k$ has relative coefficient $3k$ on the degree-two
disk and $-2k$ on the degree-three disk.

Source: Derived here for the calculation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.2, Exercise 13(a), printed p. 156. -/
lemma marked_top (k : ℤ) : topCoordinates (a.family .both) (a.secondIso.inv k) =
    Selection.both.vector (3 * k) (-2 * k) := by
  rw [← a.second_read]
  exact (congrArg Subtype.val
    ((a.secondKernel .both).apply_symm_apply (Selection.relationZ.symm k))).trans
    (Selection.relation_marked k)

end Attaching
end TwoThreeDisks
