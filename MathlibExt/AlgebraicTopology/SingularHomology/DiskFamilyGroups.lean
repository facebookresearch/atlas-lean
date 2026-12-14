/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.DiskFamilyCoordinates
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-! # Reading absolute homology from the attaching boundary -/

public noncomputable section
open Set Metric Topology Function CategoryTheory CategoryTheory.Limits AlgebraicTopology
namespace DiskFamily.Glued
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "S" => sphere (0 : V) 1
local notation "Z" => AddCommGrpCat.of ℤ
local notation "R" => relativeSingularHomologyFunctor AddCommGrpCat Z
local notation "H" => singularHomologyℤFunctor
local notation "δ" => relativeSingularBoundary AddCommGrpCat Z
variable {J Y : Type} [TopologicalSpace Y] (f : J → C(S, Y))

private abbrev b (n : ℕ) := (H n).map (pair f).map
private abbrev q (n : ℕ) := singularHomologyPairQuotientMap AddCommGrpCat Z (pair f) n
private abbrev se := singularPairShortComplex_shortExact AddCommGrpCat Z (pair f)

private lemma exact_inc (n : ℕ) : Function.Exact ((δ n).app (pair f)) (b f n) :=
  (ShortComplex.ab_exact_iff_function_exact _).mp ((se f).homology_exact₁ (n + 1) n (by simp))

private lemma exact_proj (n : ℕ) : Function.Exact (b f n) (q f n) :=
  (ShortComplex.ab_exact_iff_function_exact _).mp ((se f).homology_exact₂ n)

private lemma exact_boundary (n : ℕ) : Function.Exact (q f (n + 1)) ((δ n).app (pair f)) :=
  (ShortComplex.ab_exact_iff_function_exact _).mp ((se f).homology_exact₃ (n + 1) n (by simp))

private lemma inc_onto (n : ℕ) (hn : n ≠ 2) : Surjective (b f n) := by
  intro x; apply (exact_proj f n x).mp
  let := AddCommGrpCat.subsingleton_of_isZero (relative_other f n hn)
  exact Subsingleton.elim _ _

private lemma inc_inj (n : ℕ) (hn : n + 1 ≠ 2) : Injective (b f n) := by
  apply (injective_iff_map_eq_zero (b f n).hom).mpr
  intro x hx; obtain ⟨v, hv⟩ := (exact_inc f n x).mp hx
  let := AddCommGrpCat.subsingleton_of_isZero (relative_other f (n + 1) hn)
  rw [← hv, show v = 0 from Subsingleton.elim _ _]; exact map_zero _

def baseHomologyIso (n : ℕ) (h₁ : n ≠ 2) (h₂ : n + 1 ≠ 2) :
    singularHomologyℤ n (TopCat.of Y) ≅ singularHomologyℤ n (TopCat.of (Glued f)) :=
  (AddEquiv.ofBijective (b f n).hom ⟨inc_inj f n h₂, inc_onto f n h₁⟩).toAddCommGrpIso

-- Row of the boundary in the marked disk coordinates; it takes values in the homology
-- of the base, so it works unchanged when the base is collapsed to a point.
def attachingRow : (J →₀ ℤ) →+ singularHomologyℤ 1 (TopCat.of Y) :=
  ((relativeCoordinates f).hom ≫ (δ 1).app (pair f)).hom

def topCoordinates : singularHomologyℤ 2 (TopCat.of (Glued f)) →+ (J →₀ ℤ) :=
  (q f 2 ≫ (relativeCoordinates f).inv).hom

lemma top_range (x : J →₀ ℤ) : attachingRow f x = 0 ↔ x ∈ (topCoordinates f).range := by
  have e := exact_boundary f 1 ((relativeCoordinates f).hom x)
  change (δ 1).app (pair f) ((relativeCoordinates f).hom x) = 0 ↔ _
  rw [e]; constructor
  · rintro ⟨z, hz⟩; refine ⟨z, ?_⟩
    exact (congrArg (fun a ↦ (relativeCoordinates f).inv a) hz).trans
      (ConcreteCategory.congr_hom (relativeCoordinates f).hom_inv_id x)
  · rintro ⟨z, hz⟩; refine ⟨z, ?_⟩; change (relativeCoordinates f).inv ((q f 2) z) = x at hz
    exact (ConcreteCategory.congr_hom (relativeCoordinates f).inv_hom_id ((q f 2) z)).symm.trans
      (congrArg (fun a ↦ (relativeCoordinates f).hom a) hz)

lemma top_injective (h : IsZero (singularHomologyℤ 2 (TopCat.of Y))) :
    Injective (topCoordinates f) := by
  apply (injective_iff_map_eq_zero (topCoordinates f)).mpr
  intro x hx; change (relativeCoordinates f).inv ((q f 2) x) = 0 at hx
  have hz : (q f 2) x = 0 := by
    apply (AddCommGrpCat.mono_iff_injective (relativeCoordinates f).inv).mp inferInstance
    simpa only [map_zero] using hx
  obtain ⟨v, hv⟩ := (exact_proj f 2 x).mp hz
  let : Subsingleton ((H 2).obj (pair f).snd) := AddCommGrpCat.subsingleton_of_isZero h
  rw [← hv, show v = 0 from Subsingleton.elim _ _]; exact map_zero _

def topKernel (h : IsZero (singularHomologyℤ 2 (TopCat.of Y))) :
    singularHomologyℤ 2 (TopCat.of (Glued f)) ≃+ (attachingRow f).ker := by
  let m := (topCoordinates f).codRestrict (attachingRow f).ker fun z ↦ (top_range f _).mpr ⟨z, rfl⟩
  refine AddEquiv.ofBijective m ⟨fun x y hxy ↦ top_injective f h (congrArg Subtype.val hxy), ?_⟩
  rintro ⟨v, hv⟩; obtain ⟨z, hz⟩ := (top_range f v).mp hv; exact ⟨z, Subtype.ext hz⟩

private lemma base_kernel (x : singularHomologyℤ 1 (TopCat.of Y)) :
    b f 1 x = 0 ↔ x ∈ (attachingRow f).range := by
  rw [exact_inc f 1 x]; constructor
  · rintro ⟨v, rfl⟩; refine ⟨(relativeCoordinates f).inv v, ?_⟩
    exact congrArg (fun t ↦ (δ 1).app (pair f) t)
      (ConcreteCategory.congr_hom (relativeCoordinates f).inv_hom_id v)
  · rintro ⟨v, rfl⟩; exact ⟨(relativeCoordinates f).hom v, rfl⟩

def firstCokernel : (singularHomologyℤ 1 (TopCat.of Y) ⧸ (attachingRow f).range) ≃+
    singularHomologyℤ 1 (TopCat.of (Glued f)) := by
  let inc : singularHomologyℤ 1 (TopCat.of Y) →+ singularHomologyℤ 1 (TopCat.of (Glued f)) :=
    (b f 1).hom
  have eq : (attachingRow f).range = inc.ker := by ext x; exact (base_kernel f x).symm
  exact (QuotientAddGroup.quotientAddEquivOfEq eq).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective inc (inc_onto f 1 (by decide)))

lemma baseDegreeOne_surjective : Surjective ((H 1).map (pair f).map) := inc_onto f 1 (by decide)

lemma baseDegreeOne_zero (x : singularHomologyℤ 1 (TopCat.of Y)) :
    (H 1).map (pair f).map x = 0 ↔ x ∈ (attachingRow f).range := base_kernel f x

lemma topKernel_apply (h : IsZero (singularHomologyℤ 2 (TopCat.of Y)))
    (x : singularHomologyℤ 2 (TopCat.of (Glued f))) :
    ((topKernel f h) x).val = topCoordinates f x := by rfl

lemma topCoordinates_eq (x : singularHomologyℤ 2 (TopCat.of (Glued f))) :
    topCoordinates f x = (relativeCoordinates f).inv (singularHomologyPairQuotientMap
      AddCommGrpCat Z (pair f) 2 x) := by rfl

lemma attachingRow_single (v : J → C(S, S)) (j : J) (z : ℤ) :
    circleOrientation.hom (attachingRow v (Finsupp.single j z)) = nativeDegree (v j) * z :=
  boundary_column v j z

end DiskFamily.Glued
