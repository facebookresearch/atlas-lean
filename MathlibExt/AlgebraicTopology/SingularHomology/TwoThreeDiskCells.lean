/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.TwoThreeDiskQuotients
import Mathlib.Tactic

/-! # Classifying the closed unions of open cells -/

public noncomputable section
open Set Metric Topology Function CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DiskFamily DiskFamily.Glued
namespace TwoThreeDisks

inductive Part where
  | empty | vertex | family (t : Selection)
  deriving DecidableEq

namespace Attaching
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "S" => sphere (0 : V) 1
local notation "D" => closedBall (0 : V) 1
local notation "B" => ball (0 : V) 1
variable (a : Attaching)
local notation "Full" => Glued (a.family Selection.both)

@[expose]
def carrier : Part → Set Full
  | .empty => ∅
  | .vertex => {base vertex}
  | .family t => range (a.inclusion t)

-- Constancy on each open cell together with closedness is the intrinsic closed-subcomplex
-- test for the characteristic cell structure. The vertex is a singleton.
def CellUnion (A : Set Full) : Prop := IsClosed A ∧
  (∀ x y : S, x ≠ vertex → y ≠ vertex → (base x ∈ A ↔ base y ∈ A)) ∧
  ∀ i : Selection.both.Slot, ∀ u v : B, inside i u ∈ A ↔ inside i v ∈ A

lemma cellUnion_iff (A : Set Full) : a.CellUnion A ↔ IsClosed A ∧
    (∀ x y : S, x ≠ vertex → y ≠ vertex → (base x ∈ A ↔ base y ∈ A)) ∧
    ∀ i : Selection.both.Slot, ∀ u v : B, inside i u ∈ A ↔ inside i v ∈ A := Iff.rfl

private def center : B := ⟨0, by simp⟩

private lemma filled_implies_circle {A : Set Full} (ha : a.CellUnion A) {i : Selection.both.Slot}
    (hi : inside i center ∈ A) (y : S) : base y ∈ A := by
  let f := a.family .both
  have hclosed : IsClosed (param f i ⁻¹' A) := ha.1.preimage (continuous_param f i)
  have hc := isClosed_closedBall.isClosedEmbedding_subtypeVal.isClosedMap (param f i ⁻¹' A) hclosed
  have inc : ball (0 : V) 1 ⊆ (Subtype.val : D → V) '' (param f i ⁻¹' A) := by
    intro z hz; refine ⟨⟨z, ball_subset_closedBall hz⟩, ?_, rfl⟩
    change param f i ⟨z, _⟩ ∈ A
    rw [param_inside f i ⟨z, hz⟩]; exact (ha.2.2 i _ _).mp hi
  have all := closure_minimal inc hc
  rw [closure_ball _ one_ne_zero] at all
  have sur : Surjective (f i) := native_surjective _ (by
    change nativeDegree (a.attach i.val) ≠ 0; rw [a.degree]; cases i.val <;> decide)
  obtain ⟨u, rfl⟩ := sur y
  obtain ⟨z, hz, e⟩ := all (boundary u).prop
  have eq : z = boundary u := Subtype.ext e
  change param f i z ∈ A at hz; rwa [eq, param_boundary] at hz

private lemma all_base_of_edge {A : Set Full} (ha : a.CellUnion A) {z : S}
    (hz : z ≠ vertex) (h : base z ∈ A) (y : S) : base y ∈ A := by
  have cl := ha.1.preimage (continuous_base (a.family .both))
  let E : Set S := base ⁻¹' A
  have inc : ({vertex}ᶜ : Set S) ⊆ E := fun v hv ↦ (ha.2.1 z v hz hv).mp h
  by_contra hn
  have e : E = {vertex}ᶜ := by
    refine Subset.antisymm ?_ inc
    intro p hp eq; have ey : y = vertex := by by_contra ne; exact hn (inc ne)
    have ep : p = y := (eq_of_mem_singleton eq).trans ey.symm
    exact hn (show y ∈ E from ep ▸ hp)
  have hcl : IsClopen E := ⟨cl, e ▸ isOpen_compl_singleton⟩
  let : PathConnectedSpace (ULift.{0} S) := pathConnectedSpace_sphere 1 (by decide)
  let : PathConnectedSpace S := (Homeomorph.ulift : ULift.{0} S ≃ₜ S).pathConnectedSpace
  exact hn (show y ∈ E from hcl.eq_univ ⟨z, h⟩ ▸ mem_univ _)

private lemma exists_selection (p : Bool → Prop) : ∃ t : Selection, ∀ i, t.keep i = true ↔ p i := by
  classical
  by_cases h : p false <;> by_cases h' : p true
  · exact ⟨.both, by intro i; cases i <;> simp [Selection.keep, h, h']⟩
  · exact ⟨.two, by intro i; cases i <;> simp [Selection.keep, h, h']⟩
  · exact ⟨.three, by intro i; cases i <;> simp [Selection.keep, h, h']⟩
  · exact ⟨.neither, by intro i; cases i <;> simp [Selection.keep, h, h']⟩

/-- **Every subcomplex is one of six listed cell unions.**

Give the circle one vertex and one open edge, and attach disks of degrees two and three.
Every closed union of these open cells and the two open disks is empty, the vertex,
or the whole circle together with a choice of neither disk, one disk, or both disks.

Source: Derived here for the calculation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.2, Exercise 13(a), printed p. 156. -/
lemma classify {A : Set Full} (hA : a.CellUnion A) : ∃ p : Part, A = a.carrier p := by
  classical
  by_cases he : ∃ x, x ≠ vertex ∧ (base x : Full) ∈ A
  · obtain ⟨x, hx, hy⟩ := he; have hall := a.all_base_of_edge hA hx hy
    obtain ⟨t, ht⟩ := exists_selection (fun i ↦ (inside (allSlot i) center : Full) ∈ A)
    refine ⟨.family t, ?_⟩; ext v; cases v with
    | base y => exact ⟨fun _ ↦ range_base .., fun _ ↦ hall y⟩
    | inside i u =>
      change inside i u ∈ A ↔ inside i u ∈ range (a.inclusion t)
      rw [range_inside, ht]; exact hA.2.2 i u center
  · have hv : ∀ y : S, (base y : Full) ∈ A → y = vertex := fun y h ↦ by
      by_contra e; exact he ⟨y, e, h⟩
    have no (i : Selection.both.Slot) (z : B) : (inside i z : Full) ∉ A := by
      intro hz; let c := a.filled_implies_circle hA ((hA.2.2 i z center).mp hz)
      have ht := hv (northPt 1) (c _); have hs := hv (southPt 1) (c _)
      exact northPt_ne_southPt 1 (ht.trans hs.symm)
    by_cases hb : (base vertex : Full) ∈ A
    · refine ⟨.vertex, ?_⟩; ext v; cases v with
      | base y => exact ⟨fun h ↦ congrArg base (hv y h), fun e ↦ (Glued.base.inj e).symm ▸ hb⟩
      | inside i u => exact iff_of_false (no i u) (fun e ↦ by cases e)
    · refine ⟨.empty, Set.eq_empty_iff_forall_notMem.mpr ?_⟩; rintro (y | ⟨i, u⟩)
      · intro h; exact hb (hv y h ▸ h)
      · exact no i u

lemma carrier_is_subcomplex (p : Part) : a.CellUnion (a.carrier p) := by
  cases p with
  | empty => exact ⟨isClosed_empty, fun _ _ _ _ ↦ Iff.rfl, fun _ _ _ ↦ Iff.rfl⟩
  | vertex =>
    have e : ({base vertex} : Set Full) = base '' ({vertex} : Set S) := by simp
    refine ⟨?_, ?_, ?_⟩
    · change IsClosed ({base vertex} : Set Full); rw [e]
      exact (base_closedEmbedding (a.family .both)).isClosedMap _ isClosed_singleton
    · intro x y hx hy
      exact iff_of_false (fun eq ↦ hx (Glued.base.inj eq)) (fun eq ↦ hy (Glued.base.inj eq))
    · intro _ _ _; exact iff_of_false (fun e ↦ by cases e) (fun e ↦ by cases e)
  | family t => exact ⟨(a.isClosedEmbedding_inclusion t).isClosed_range,
      fun _ _ _ _ ↦ iff_of_true (range_base ..) (range_base ..),
      fun j z u ↦ (a.range_inside t j z).trans (a.range_inside t j u).symm⟩

end Attaching
end TwoThreeDisks
