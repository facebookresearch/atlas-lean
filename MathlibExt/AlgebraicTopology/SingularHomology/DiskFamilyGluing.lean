/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Category.TopCat.PushoutOpenComplement
public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Tactic

/-! # Attaching a family of disks by continuous maps on their boundaries -/

public noncomputable section
open Topology Set Metric Function
namespace DiskFamily
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "S" => sphere (0 : V) 1
local notation "D" => closedBall (0 : V) 1
local notation "B" => ball (0 : V) 1
variable {J Y : Type} [TopologicalSpace Y] (f : J → C(S, Y))

inductive Glued (f : J → C(S, Y)) where
  | base (y : Y)
  | inside (j : J) (z : B)

namespace Glued

@[expose]
def boundary (z : S) : D :=
  ⟨z.val, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp z.2).le⟩

def param (j : J) (z : D) : Glued f := by
  classical
  exact if h : z.val ∈ ball (0 : V) 1 then inside j ⟨z.val, h⟩ else base (f j
    ⟨z.val, mem_sphere_zero_iff_norm.mpr <| le_antisymm (mem_closedBall_zero_iff.mp z.2)
      (le_of_not_gt (fun h' ↦ h (mem_ball_zero_iff.mpr h')))⟩)

lemma param_boundary (j : J) (z : S) : param f j (boundary z) = base (f j z) := by
  classical
  have hn := mem_sphere_zero_iff_norm.mp z.prop
  simp [param, boundary, hn]

lemma param_inside (j : J) (z : B) :
    param f j ⟨z.val, ball_subset_closedBall z.prop⟩ = inside j z := by
  classical
  simp [param, z.prop]

def project (x : Y ⊕ (Σ _ : J, D)) : Glued f := x.elim base fun a ↦ param f a.1 a.2

instance : TopologicalSpace (Glued f) := TopologicalSpace.coinduced (project f) inferInstance

private lemma project_quotient : IsQuotientMap (project f) := by
  refine ⟨⟨rfl⟩, ?_⟩
  rintro (y | ⟨j, z⟩)
  · exact ⟨.inl y, rfl⟩
  · exact ⟨.inr ⟨j, ⟨z.val, ball_subset_closedBall z.prop⟩⟩, param_inside ..⟩

lemma continuous_iff {W : Type*} [TopologicalSpace W] (g : Glued f → W) : Continuous g ↔
    Continuous (g ∘ base) ∧ ∀ j, Continuous (g ∘ param f j) := by
  rw [(project_quotient f).continuous_iff, continuous_sum_dom, continuous_sigma_iff]
  rfl

lemma continuous_base : Continuous (base : Y → Glued f) :=
  (project_quotient f).continuous.comp continuous_inl

lemma continuous_param (j : J) : Continuous (param f j) :=
  (project_quotient f).continuous.comp (continuous_inr.comp continuous_sigmaMk)

def desc {W : Type*} [TopologicalSpace W] (g : C(Y, W)) (v : J → C(D, W))
    (hv : ∀ j z, v j (boundary z) = g (f j z)) : C(Glued f, W) := by
  let a : Glued f → W := fun x ↦ match x with
    | .base y => g y
    | .inside j z => v j ⟨z.val, ball_subset_closedBall z.prop⟩
  have h (j : J) (z : D) : a (param f j z) = v j z := by
    unfold param; split_ifs with hz
    · rfl
    · exact (hv j _).symm
  exact ⟨a, (continuous_iff f _).mpr ⟨g.continuous, fun j ↦ by
    change Continuous (fun z ↦ a (param f j z)); simpa only [h] using (v j).continuous⟩⟩

lemma desc_base {W : Type*} [TopologicalSpace W] (g : C(Y, W)) (v : J → C(D, W))
    (hv : ∀ j z, v j (boundary z) = g (f j z)) (y : Y) :
    desc f g v hv (base y) = g y := by rfl

lemma desc_param {W : Type*} [TopologicalSpace W] (g : C(Y, W)) (v : J → C(D, W))
    (hv : ∀ j z, v j (boundary z) = g (f j z)) (j : J) (z : D) :
    desc f g v hv (param f j z) = v j z := by
  unfold param; split_ifs with hz
  · rfl
  · exact (hv j _).symm

lemma reps (x : Glued f) : (∃ y, x = base y) ∨ ∃ j z, x = param f j z := by
  cases x with
  | base y => exact Or.inl ⟨y, rfl⟩
  | inside j z => exact Or.inr ⟨j, _, (param_inside f j z).symm⟩

@[expose]
def inner (z : Σ _ : J, B) : Glued f := inside z.1 z.2

private lemma inner_param (j : J) (z : D) (U : Set (Σ _ : J, B)) :
    param f j z ∈ inner f '' U ↔ ∃ h : z.val ∈ ball (0 : V) 1, ⟨j, ⟨z.val, h⟩⟩ ∈ U := by
  unfold param; split_ifs with h
  · constructor
    · rintro ⟨⟨k, u⟩, hu, e⟩; change inside k u = inside j _ at e; cases e; exact ⟨h, hu⟩
    · rintro ⟨h', hu⟩; exact ⟨_, hu, rfl⟩
  · constructor
    · rintro ⟨⟨k, u⟩, _, e⟩; contradiction
    · rintro ⟨h', _⟩; exact (h h').elim

lemma inner_openEmbedding : IsOpenEmbedding (inner f) := by
  have cont : Continuous (inner f) := continuous_sigma fun j ↦
    ((continuous_param f j).comp (continuous_subtype_val.subtype_mk fun x ↦
      ball_subset_closedBall x.prop)).congr (fun x ↦ param_inside f j x)
  have inj : Injective (inner f) := by rintro ⟨i, x⟩ ⟨j, y⟩ h; cases h; rfl
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap cont inj
  intro U hu; rw [← (project_quotient f).isOpen_preimage, isOpen_sum_iff]; constructor
  · have e : Sum.inl ⁻¹' (project f ⁻¹' inner f '' U) = ∅ := by
      ext y; constructor
      · rintro ⟨⟨j, z⟩, _, he⟩; contradiction
      · simp
    rw [e]; exact isOpen_empty
  · rw [isOpen_sigma_iff]; intro j
    let part : Set B := {z | (⟨j, z⟩ : Σ _ : J, B) ∈ U}
    have hpart : IsOpen part := hu.preimage (continuous_sigmaMk (i := j))
    have ho : IsOpen ((Subtype.val : B → V) '' part) :=
      isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _ hpart
    convert ho.preimage (continuous_subtype_val : Continuous (Subtype.val : D → V)) using 1
    ext z; change param f j z ∈ inner f '' U ↔ _; rw [inner_param]; constructor
    · rintro ⟨hz, h⟩; exact ⟨⟨_, hz⟩, h, rfl⟩
    · rintro ⟨⟨x, hx⟩, hh, he⟩; change x = z.val at he; subst x; exact ⟨hx, hh⟩

lemma base_closedEmbedding : IsClosedEmbedding (base : Y → Glued f) := by
  have inj : Injective (base : Y → Glued f) := fun _ _ ↦ Glued.base.inj
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap (continuous_base f) inj
  intro U hu; rw [← (project_quotient f).isClosed_preimage, isClosed_sum_iff]; constructor
  · convert hu using 1; ext y; change base y ∈ base '' U ↔ y ∈ U; simp [inj.mem_set_image]
  · rw [isClosed_sigma_iff]; intro j
    have hc : IsClosed ((Subtype.val : S → V) '' ((f j) ⁻¹' U)) :=
      isClosed_sphere.isClosedEmbedding_subtypeVal.isClosedMap _ (hu.preimage (f j).continuous)
    convert hc.preimage (continuous_subtype_val : Continuous (Subtype.val : D → V)) using 1
    ext z; change param f j z ∈ base '' U ↔ _; unfold param; split_ifs with hz
    · constructor
      · rintro ⟨y, _, he⟩; contradiction
      · rintro ⟨⟨x, hx⟩, _, he⟩; change x = z.val at he; subst x
        exact (not_lt_of_ge (mem_sphere_zero_iff_norm.mp hx).ge (mem_ball_zero_iff.mp hz)).elim
    · constructor
      · rintro ⟨y, hy, he⟩; exact ⟨_, (Glued.base.inj he) ▸ hy, rfl⟩
      · rintro ⟨⟨x, hx⟩, hy, he⟩; change x = z.val at he; subst x; exact ⟨_, hy, rfl⟩

lemma closed_iff (A : Set (Glued f)) : IsClosed A ↔
    IsClosed (base ⁻¹' A) ∧ ∀ j, IsClosed (param f j ⁻¹' A) := by
  rw [← (project_quotient f).isClosed_preimage, isClosed_sum_iff, isClosed_sigma_iff]; rfl

lemma param_eq_base_iff (j : J) (z : D) (y : Y) : param f j z = base y ↔
    ∃ u : S, boundary u = z ∧ f j u = y := by
  constructor
  · intro e; unfold param at e; split_ifs at e with h
    exact ⟨_, rfl, Glued.base.inj e⟩
  · rintro ⟨u, rfl, rfl⟩; exact param_boundary f j u

lemma param_cases (j : J) (z : D) :
    (∃ u : S, z = boundary u) ∨ ∃ u : B, u.val = z.val ∧ param f j z = inside j u := by
  by_cases h : z.val ∈ ball (0 : V) 1
  · right; exact ⟨⟨z.val, h⟩, rfl, param_inside f j ⟨z.val, h⟩⟩
  · left; refine ⟨⟨z.val, mem_sphere_zero_iff_norm.mpr ?_⟩, rfl⟩
    exact le_antisymm (mem_closedBall_zero_iff.mp z.prop)
      (le_of_not_gt fun h' ↦ h (mem_ball_zero_iff.mpr h'))

open CategoryTheory CategoryTheory.Limits

def edgeMap : TopCat.of (Σ _ : J, S) ⟶ TopCat.of Y :=
  TopCat.ofHom ⟨fun x ↦ f x.1 x.2, continuous_sigma fun j ↦ (f j).continuous⟩

def rims (J : Type) : TopCat.of (Σ _ : J, S) ⟶ TopCat.of (Σ _ : J, D) :=
  TopCat.ofHom ⟨fun x ↦ ⟨x.1, boundary x.2⟩, continuous_sigma fun _ ↦
    continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _)⟩

def diskMap : TopCat.of (Σ _ : J, D) ⟶ TopCat.of (Glued f) :=
  TopCat.ofHom ⟨fun z ↦ param f z.1 z.2, continuous_sigma (continuous_param f)⟩

lemma edgeMap_apply (j : J) (u : S) : edgeMap f ⟨j, u⟩ = f j u := by rfl

lemma rims_apply (j : J) (u : S) : rims J ⟨j, u⟩ = ⟨j, boundary u⟩ := by rfl

lemma diskMap_apply (j : J) (z : D) : diskMap f ⟨j, z⟩ = param f j z := by rfl

set_option maxHeartbeats 650000 in
-- Evaluating the cocone legs unfolds the bundled coproduct and its two structure maps.
/-- **Attaching a family of disks is a topological pushout.**

Let $f_j:S^1\to Y$ be continuous maps indexed by a set $J$. Attach the closed disks to
$Y$ by identifying each boundary point $u$ of disk $j$ with $f_j(u)$. The inclusion of
$Y$ and the family of characteristic disk maps form a pushout square of topological spaces
over the disjoint union of their boundary circles.

Source: Derived here for the calculation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.2, Exercise 13(a), printed p. 156. -/
lemma isPushout : IsPushout (edgeMap f) (rims J)
    (TopCat.ofHom (⟨base, continuous_base f⟩ : C(Y, Glued f))) (diskMap f) := by
  let L := TopCat.ofHom (⟨base, continuous_base f⟩ : C(Y, Glued f))
  have w : edgeMap f ≫ L = rims J ≫ diskMap f := by
    apply TopCat.ext; rintro ⟨j, z⟩; exact (param_boundary f j z).symm
  let tiles (s : PushoutCocone (edgeMap f) (rims J)) (j : J) : C(D, s.pt) :=
    ⟨fun z ↦ s.inr (⟨j, z⟩ : Σ _ : J, D), s.inr.hom.continuous.comp continuous_sigmaMk⟩
  have hw (s) (j : J) (z : S) : tiles s j (boundary z) = s.inl (f j z) :=
    (ConcreteCategory.congr_hom s.condition (⟨j, z⟩ : Σ _ : J, S)).symm
  let lift (s : PushoutCocone (edgeMap f) (rims J)) : TopCat.of (Glued f) ⟶ s.pt :=
    TopCat.ofHom (desc f s.inl.hom (tiles s) (hw s))
  apply IsPushout.of_isColimit (c := PushoutCocone.mk L (diskMap f) w)
  refine PushoutCocone.IsColimit.mk w lift ?_ ?_ ?_
  · intro s; apply TopCat.ext; intro y; exact desc_base f s.inl.hom (tiles s) (hw s) y
  · intro s; apply TopCat.ext; rintro ⟨j, z⟩; exact desc_param f s.inl.hom (tiles s) (hw s) j z
  · intro s m hm hn; apply TopCat.ext; intro x
    rcases reps f x with ⟨y, rfl⟩ | ⟨j, z, rfl⟩
    · exact (ConcreteCategory.congr_hom hm y).trans (desc_base f s.inl.hom (tiles s) (hw s) y).symm
    · change m (param f j z) = desc f s.inl.hom (tiles s) (hw s) (param f j z)
      have h := congrArg (fun k : TopCat.of (Σ _ : J, D) ⟶ s.pt ↦ k ⟨j, z⟩) hn
      change m (param f j z) = tiles s j z at h
      exact h.trans (desc_param f s.inl.hom (tiles s) (hw s) j z).symm

end Glued
end DiskFamily
