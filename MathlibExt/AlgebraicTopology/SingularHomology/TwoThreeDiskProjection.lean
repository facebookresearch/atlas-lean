/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.TwoThreeDiskQuotients
import Mathlib.Tactic

/-! # The homology map induced by collapsing a disk subcomplex -/

public noncomputable section
open Set Metric Topology Function CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DiskFamily DiskFamily.Glued
namespace TwoThreeDisks.Attaching
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "S" => sphere (0 : V) 1
local notation "D" => closedBall (0 : V) 1
local notation "Z" => AddCommGrpCat.of ℤ
local notation "R" => relativeSingularHomologyFunctor AddCommGrpCat Z
local notation "H" => singularHomologyℤFunctor
variable (a : Attaching) (t : Selection)
local notation "Full" => Glued (a.family Selection.both)
local notation "Target" => Glued (pointFamily t.complement)

private def projectionPair : Glued.pair (a.family .both) ⟶ Glued.pair (pointFamily t.complement) :=
  TopPair.ofHom (TopCat.ofHom (a.projectOnto t)) (TopCat.ofHom (.const S ())) (by
    ext x; exact (a.project_base t x).symm)

private lemma remaining_leg (j : t.complement.Slot) :
    characteristic (a.family .both) (allSlot j.val) ≫ a.projectionPair t =
      characteristic (pointFamily t.complement) j := by
  ext x
  · rfl
  · exact a.project_remains t j x

private def dot : TopPair := TopPair.diag.obj (TopCat.of Unit)
private def toDot : diskPair ⟶ dot := TopPair.ofHom (TopCat.ofHom (.const D ()))
  (TopCat.ofHom (.const S ())) (by rfl)
private def fromDot : dot ⟶ Glued.pair (pointFamily t.complement) :=
  TopPair.ofHom (TopCat.ofHom (.const Unit (Glued.base ()))) (𝟙 _) (by rfl)
private lemma dot_zero : IsZero ((R 2).obj dot) := by
  let : ContractibleSpace dot.fst := inferInstanceAs (ContractibleSpace Unit)
  exact (isZero_reducedSingularHomology_of_contractible AddCommGrpCat Z 1 Unit).of_iso
    (relativeSingularHomologyReducedIsoOfContractibleAmbient AddCommGrpCat Z dot 1)

private lemma removed_leg (j : Selection.both.Slot) (hj : t.keep j.val = true) :
    (R 2).map (characteristic (a.family .both) j ≫ a.projectionPair t) = 0 := by
  have e : characteristic (a.family .both) j ≫ a.projectionPair t = toDot ≫ fromDot t := by
    ext z
    · rfl
    · exact a.project_kept t j hj z
  rw [e, Functor.map_comp, dot_zero.eq_of_tgt ((R 2).map toDot) 0, zero_comp]

private def survivorEmbedding (t : Selection) : t.complement.Slot ↪ Selection.both.Slot where
  toFun i := allSlot i.val
  inj' _ _ h := Subtype.ext (congrArg (fun z : Selection.both.Slot ↦ z.val) h)

private def restrictCoeffs : (Selection.both.Slot →₀ ℤ) →+ (t.complement.Slot →₀ ℤ) :=
  Finsupp.comapDomain.addMonoidHom (survivorEmbedding t).injective

private lemma restrict_keep (j : Selection.both.Slot) (k : ℤ) (hj : t.keep j.val = true) :
    restrictCoeffs t (Finsupp.single j k) = 0 := by
  apply Finsupp.comapDomain_single_of_notMem_range (f := survivorEmbedding t) _ k
  rintro ⟨i, rfl⟩
  have h := i.prop
  change t.keep i.val = true at hj
  rw [Selection.complement_keep, hj] at h; contradiction

private lemma restrict_left (j : t.complement.Slot) (k : ℤ) :
    restrictCoeffs t (Finsupp.single (allSlot j.val) k) = Finsupp.single j k :=
  Finsupp.comapDomain_single (survivorEmbedding t) j k _

private lemma rel_mark (v : Selection.both.Slot →₀ ℤ) :
    (R 2).map (a.projectionPair t) ((relativeCoordinates (a.family .both)).hom v) =
      (relativeCoordinates (pointFamily t.complement)).hom (restrictCoeffs t v) := by
  let e := relativeCoordinates (a.family .both)
  let g := relativeCoordinates (pointFamily t.complement)
  have eq : ((R 2).map (a.projectionPair t)).hom.comp e.hom.hom =
      g.hom.hom.comp (restrictCoeffs t) := by
    apply Finsupp.addHom_ext; intro j k
    have h := ConcreteCategory.congr_hom (single_cell (a.family .both) j) k
    change (R 2).map (a.projectionPair t) (e.hom (Finsupp.single j k)) = _
    change e.hom (Finsupp.single j k) =
      (R 2).map (characteristic (a.family .both) j) (diskOrientation.inv k) at h
    rw [h]
    change ((R 2).map (characteristic (a.family .both) j) ≫ (R 2).map (a.projectionPair t)) _ = _
    rw [← Functor.map_comp]; change _ = g.hom (restrictCoeffs t (Finsupp.single j k))
    by_cases hj : t.keep j.val = true
    · rw [a.removed_leg t j hj, restrict_keep t j k hj, map_zero]; rfl
    · let i : t.complement.Slot := ⟨j.val, by rw [Selection.complement_keep]; simpa using hj⟩
      change (R 2).map (characteristic (a.family .both) (allSlot i.val) ≫ a.projectionPair t) _ =
        g.hom (restrictCoeffs t (Finsupp.single (allSlot i.val) k))
      rw [remaining_leg, restrict_left]
      exact (ConcreteCategory.congr_hom (single_cell (pointFamily t.complement) i) k).symm
  exact DFunLike.congr_fun eq v

private lemma point_base_zero (n : ℕ) (h : n ≠ 0) : IsZero (singularHomologyℤ n (TopCat.of Unit)) :=
  isZero_singularHomologyℤ_of_contractible n h Unit

def pointTop : singularHomologyℤ 2 (TopCat.of (Glued (pointFamily t))) ≃+ (t.Slot →₀ ℤ) := by
  apply AddEquiv.ofBijective (topCoordinates (pointFamily t))
  refine ⟨top_injective _ (point_base_zero 2 (by decide)), ?_⟩
  intro y; apply (top_range _ y).mp
  let := AddCommGrpCat.subsingleton_of_isZero (point_base_zero 1 (by decide))
  exact Subsingleton.elim _ _

lemma quotient_one : IsZero (singularHomologyℤ 1 (TopCat.of (Glued (pointFamily t)))) := by
  have hz := point_base_zero 1 (by decide)
  apply AddCommGrpCat.isZero_iff_subsingleton.mpr
  apply _root_.subsingleton_of_forall_eq 0; intro x
  obtain ⟨u, rfl⟩ := baseDegreeOne_surjective (pointFamily t) x
  have e : u = 0 := (AddCommGrpCat.subsingleton_of_isZero hz).elim _ _
  rw [e, map_zero]; rfl

def quotientTop : singularHomologyℤ 2 (TopCat.of (Quotient (pin (range (a.inclusion t))))) ≅
    AddCommGrpCat.of (t.complement.Slot →₀ ℤ) :=
  (H 2).mapIso (TopCat.isoOfHomeo (a.quotientHomeo t)) ≪≫ (pointTop t.complement).toAddCommGrpIso

private lemma top_projection (x : singularHomologyℤ 2 (TopCat.of Full)) :
    topCoordinates (pointFamily t.complement) ((H 2).map (TopCat.ofHom (a.projectOnto t)) x) =
      restrictCoeffs t (topCoordinates (a.family .both) x) := by
  rw [topCoordinates_eq, topCoordinates_eq]
  let q := singularHomologyPairQuotientMap AddCommGrpCat Z
  let e := relativeCoordinates (a.family .both)
  let g := relativeCoordinates (pointFamily t.complement)
  let z := q (Glued.pair (a.family .both)) 2 x
  have eq := ConcreteCategory.congr_hom
    (singularHomologyPairQuotientMap_naturality AddCommGrpCat Z 2
    (a.projectionPair t)) x
  change (R 2).map (a.projectionPair t) z = q (Glued.pair (pointFamily t.complement)) 2
    ((H 2).map (TopCat.ofHom (a.projectOnto t)) x) at eq
  change g.inv _ = restrictCoeffs t (e.inv z)
  refine (congrArg (fun u ↦ g.inv u) eq.symm).trans ?_
  have h := a.rel_mark t (e.inv z)
  change (R 2).map _ (e.hom (e.inv z)) = g.hom _ at h
  rw [show e.hom (e.inv z) = z from ConcreteCategory.congr_hom e.inv_hom_id z] at h
  exact (congrArg (fun y ↦ g.inv y) h).trans (ConcreteCategory.congr_hom g.hom_inv_id _)

/-- **Collapsing disk subcomplexes preserves the signed coefficients on surviving disks.**

In the complex formed by attaching degree-two and degree-three disks to a circle,
collapse the circle together with a selection of disks. For an integer $k$, take the
absolute second-homology class whose two relative coefficients sum to $k$. In the
quotient its coefficient is $3k$ on the degree-two disk if it survives, and $-2k$ on
the degree-three disk if it survives, in the relative disk orientations.

Source: Derived here for the calculation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.2, Exercise 13(a), printed p. 156. -/
lemma quotient_marked (k : ℤ) (j : t.complement.Slot) :
    (a.quotientTop t).hom ((H 2).map (TopCat.ofHom ⟨Quotient.mk (pin (range (a.inclusion t))),
      continuous_quotient_mk'⟩) (a.secondIso.inv k)) j = if j.val then -2 * k else 3 * k := by
  let q : TopCat.of Full ⟶ TopCat.of (Quotient (pin (range (a.inclusion t)))) :=
    TopCat.ofHom ⟨Quotient.mk _, continuous_quotient_mk'⟩
  let h : TopCat.of (Quotient (pin (range (a.inclusion t)))) ⟶ TopCat.of Target :=
    (TopCat.isoOfHomeo (a.quotientHomeo t)).hom
  have eq : q ≫ h = TopCat.ofHom (a.projectOnto t) := by ext x; exact a.quotientHomeo_mk t x
  change topCoordinates (pointFamily t.complement)
    (((H 2).map q ≫ (H 2).map h) (a.secondIso.inv k)) j = _
  rw [← Functor.map_comp, eq, top_projection, marked_top]; rfl

end TwoThreeDisks.Attaching
