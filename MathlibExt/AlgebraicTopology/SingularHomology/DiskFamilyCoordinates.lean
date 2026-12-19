/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.DiskFamilyRelative
public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.IntegerDegree
public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.IntegralGroups
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBaseCases
public import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic

/-! # Relative generators and their oriented boundary classes -/

public noncomputable section
open Set Metric Topology Function CategoryTheory CategoryTheory.Limits AlgebraicTopology
namespace DiskFamily.Glued
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "S" => sphere (0 : V) 1
local notation "D" => closedBall (0 : V) 1
local notation "Z" => AddCommGrpCat.of ℤ
private abbrev homology (n : ℕ) : TopCat.{0} ⥤ AddCommGrpCat.{0} :=
  (singularHomologyFunctor AddCommGrpCat.{0} n).obj Z
local notation "R" => relativeSingularHomologyFunctor AddCommGrpCat Z
local notation "Red" => reducedSingularHomologyFunctor AddCommGrpCat Z
local notation "δ" => relativeSingularBoundary AddCommGrpCat Z
variable {J Y : Type} [TopologicalSpace Y] (f : J → C(S, Y))

private def sphereIso : TopCat.of S ≅ TopCat.sphere.{0} 1 := TopCat.isoOfHomeo Homeomorph.ulift.symm

def nativeDegree (v : C(S, S)) : ℤ :=
  sphereIntegerDegree (sphereIso.inv ≫ TopCat.ofHom v ≫ sphereIso.hom)

lemma nativeDegree_eq (v : C(S, S)) : nativeDegree v = sphereIntegerDegree
    (TopCat.ofHom (X := TopCat.sphere.{0} 1) (Y := TopCat.sphere.{0} 1)
      ⟨fun z ↦ ULift.up (v z.down),
        continuous_uliftUp.comp (v.continuous.comp continuous_uliftDown)⟩) := by
  rfl

private def redCircle : (Red 1).obj (TopCat.of S) ≅ Z :=
  (Red 1).mapIso sphereIso ≪≫ reducedSphereHomologyIso Z 1

def circleOrientation : singularHomologyℤ 1 (TopCat.of S) ≅ Z :=
  ((reducedSingularHomologyFunctorIso.{0} AddCommGrpCat.{0} Z 1 (by decide)).app
    (TopCat.of S)).symm ≪≫
    redCircle

private instance disk_contractible : ContractibleSpace diskPair.fst :=
  contractibleSpace_closedBall (by norm_num : (0 : ℝ) ≤ 1)

def diskOrientation : (R 2).obj diskPair ≅ Z :=
  relativeSingularHomologyReducedIsoOfContractibleAmbient AddCommGrpCat Z diskPair 1 ≪≫ redCircle

private lemma red_deg (v : C(S, S)) : redCircle.inv ≫ (Red 1).map (TopCat.ofHom v) ≫ redCircle.hom =
    reducedSphereDegreeEndomorphism Z 1 (sphereIso.inv ≫ TopCat.ofHom v ≫ sphereIso.hom) := by
  simp [redCircle, reducedSphereDegreeEndomorphism, Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
-- The reduced and absolute sphere comparisons are represented by iterated homology functors.
private lemma column (v : C(S, S)) : diskOrientation.inv ≫ (δ 1).app diskPair ≫
    (homology 1).map (TopCat.ofHom v) ≫ circleOrientation.hom =
    reducedSphereDegreeEndomorphism Z 1 (sphereIso.inv ≫ TopCat.ofHom v ≫ sphereIso.hom) := by
  let k := relativeSingularHomologyReducedIsoOfContractibleAmbient AddCommGrpCat Z diskPair 1
  let e := reducedSingularHomologyFunctorIso.{0} AddCommGrpCat.{0} Z 1 (by decide)
  have h : k.hom ≫ e.hom.app (TopCat.of S) = (δ 1).app diskPair :=
    by
      dsimp only [k, e]; rw [reducedSingularHomologyFunctorIso_hom];
      exact relativeSingularHomologyReducedIsoOfContractibleAmbient_hom_ι AddCommGrpCat Z diskPair 1
  change (redCircle.inv ≫ k.inv) ≫ (δ 1).app diskPair ≫ (homology 1).map (TopCat.ofHom v) ≫
    (e.inv.app (TopCat.of S) ≫ redCircle.hom) = _
  rw [← h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [show (homology 1).map (TopCat.ofHom v) ≫ e.inv.app _ ≫ redCircle.hom =
      e.inv.app _ ≫ (Red 1).map (TopCat.ofHom v) ≫ redCircle.hom from e.inv.naturality_assoc _ _]
  rw [Iso.hom_inv_id_app_assoc]; exact red_deg v

lemma disk_other (n : ℕ) (h : n ≠ 2) : IsZero ((R n).obj diskPair) := by
  cases n with
  | zero =>
    apply isZero_relativeSingularHomologyZero_of_pathConnectedSpace
    exact ⟨sphereIso.inv (ULift.up ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩)⟩
  | succ k =>
    let e := relativeSingularHomologyReducedIsoOfContractibleAmbient AddCommGrpCat Z diskPair k ≪≫
      (Red k).mapIso sphereIso
    exact (isZero_reducedSphereHomology_of_ne Z 1 k (by omega)).of_iso e

lemma relative_other (n : ℕ) (h : n ≠ 2) : IsZero ((R n).obj (pair f)) := by
  let e := relativeDisks f n Z
  apply IsZero.of_iso _ e.symm
  apply (IsZero.iff_id_eq_zero _).mpr
  apply Sigma.hom_ext; intro j; simp only [Category.comp_id, Limits.comp_zero]
  exact (disk_other n h).eq_of_src _ _

private def coefficientCone (J : Type) : Cofan (fun _ : J ↦ Z) :=
  Cofan.mk (AddCommGrpCat.of (J →₀ ℤ)) fun j ↦ AddCommGrpCat.ofHom (Finsupp.singleAddHom j)

private def coefficientColimit (J : Type) : IsColimit (coefficientCone J) :=
  Cofan.IsColimit.mk (coefficientCone J)
    (fun c ↦ AddCommGrpCat.ofHom (Finsupp.liftAddHom fun i ↦ (c.inj i).hom))
    (fun c i ↦
      AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ Finsupp.liftAddHom_apply_single _ i z))
    (fun c m hm ↦ by
      apply AddCommGrpCat.hom_ext; apply Finsupp.addHom_ext; intro i z
      exact (ConcreteCategory.congr_hom (hm i) z).trans
        (Finsupp.liftAddHom_apply_single (fun t ↦ (c.inj t).hom) i z).symm)

private def cellsZ (J : Type) : AddCommGrpCat.of (J →₀ ℤ) ≅ ∐ fun _ : J ↦ Z :=
  (coefficientColimit J).coconePointUniqueUpToIso (colimit.isColimit _)

private lemma coeff_single (j : J) : AddCommGrpCat.ofHom (Finsupp.singleAddHom j) ≫
    (cellsZ J).hom = Sigma.ι (fun _ : J ↦ Z) j :=
  (coefficientColimit J).comp_coconePointUniqueUpToIso_hom _ (Discrete.mk j)

def relativeCoordinates : AddCommGrpCat.of (J →₀ ℤ) ≅ (R 2).obj (pair f) :=
  cellsZ J ≪≫ Sigma.mapIso (fun _ : J ↦ diskOrientation.symm) ≪≫ relativeDisks f 2 Z

lemma single_cell (j : J) : AddCommGrpCat.ofHom (Finsupp.singleAddHom j) ≫
    (relativeCoordinates f).hom = diskOrientation.inv ≫ (R 2).map (characteristic f j) := by
  unfold relativeCoordinates; simp only [Iso.trans_hom]
  rw [← Category.assoc, coeff_single, ← Category.assoc, Sigma.ι_mapIso_hom,
    Category.assoc, relativeDisks_leg]
  rfl

/-- **The boundary of a marked relative disk class is the degree of its attaching loop.**

Attach two-dimensional disks to a circle. In degree two use one integral coordinate
per disk, oriented by the connecting map of the disk and boundary circle. If an element
has coefficient $z$ at disk $j$ and zero elsewhere, its relative boundary in the
oriented first homology of the base circle has coefficient $\deg(f_j)z$.

Source: Derived here for the calculation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.2, Exercise 13(a), printed p. 156. -/
lemma boundary_column (v : J → C(S, S)) (j : J) (z : ℤ) :
    circleOrientation.hom ((δ 1).app (pair v) ((relativeCoordinates v).hom (Finsupp.single j z))) =
      nativeDegree (v j) * z := by
  have e := ConcreteCategory.congr_hom (single_cell v j) z
  have h := ConcreteCategory.congr_hom ((δ 1).naturality (characteristic v j))
    (diskOrientation.inv z)
  change (relativeCoordinates v).hom (Finsupp.single j z) =
    (R 2).map (characteristic v j) (diskOrientation.inv z) at e
  change (δ 1).app (pair v) ((R 2).map (characteristic v j) (diskOrientation.inv z)) =
    (homology 1).map (TopCat.ofHom (v j)) ((δ 1).app diskPair (diskOrientation.inv z)) at h
  rw [e, h]
  apply (ConcreteCategory.congr_hom (column (v j)) z).trans
  simpa [nativeDegree] using (reducedSphereDegreeEndomorphism_apply_eq_zsmul Z
    (sphereIso.inv ≫ TopCat.ofHom (v j) ≫ sphereIso.hom) z)

set_option maxHeartbeats 650000 in
-- Elaborating the factorization compares reduced homology through two sphere models.
lemma native_surjective (v : C(S, S)) (h : nativeDegree v ≠ 0) : Surjective v := by
  intro y; by_contra notHit
  have hy (x : S) : v x ≠ y := fun h ↦ notHit ⟨x, h⟩
  let W := ({y}ᶜ : Set S)
  let : Fact (Module.finrank ℝ V = 1 + 1) := ⟨by simp⟩
  let : ContractibleSpace W := contractibleSpace_sphere_compl_singleton 1 y
  let v' : TopCat.of S ⟶ TopCat.of W :=
    TopCat.ofHom ⟨fun x ↦ ⟨v x, hy x⟩, v.continuous.subtype_mk _⟩
  let inc : TopCat.of W ⟶ TopCat.of S := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have e := reducedSphereDegreeEndomorphism_eq_zero_of_factorization Z 1 (sphereIso.inv ≫ v')
    (inc ≫ sphereIso.hom) (f := sphereIso.inv ≫ TopCat.ofHom v ≫ sphereIso.hom) (by rfl)
    (isZero_reducedSingularHomology_of_contractible AddCommGrpCat Z 1 W)
  apply h
  change reducedSphereDegreeEndomorphism Z 1
     (sphereIso.inv ≫ TopCat.ofHom v ≫ sphereIso.hom) (1 : ℤ) = 0
  rw [e]; rfl

end DiskFamily.Glued
