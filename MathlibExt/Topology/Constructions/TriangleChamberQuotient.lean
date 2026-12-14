/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import Mathlib.Tactic

/-! # The topological quotient of finite three-colored chambers -/

public noncomputable section
open Convexity Set Function Topology
universe u
namespace TriangleSurface

structure Chambers (D : Type u) where
  across : Fin 3 → Equiv.Perm D
  back (i) : Involutive (across i)
  other (i) (d : D) : across i d ≠ d

namespace Chambers
variable {D : Type u} (C : Chambers D)
local notation "Δ" => StdSimplex ℝ (Fin 3)
local notation "Raw" => Σ _ : D, Δ

inductive Join : Raw → Raw → Prop
  | seam (c : D) (w : Δ) (i : Fin 3) (hz : w.weights i = 0) :
    Join ⟨c, w⟩ ⟨C.across i c, w⟩

abbrev Space := Quot C.Join

@[expose]
def point (d : D) : C(Δ, C.Space) :=
  ⟨fun w ↦ Quot.mk _ ⟨d, w⟩, continuous_quot_mk.comp continuous_sigmaMk⟩

lemma reps (p : C.Space) : ∃ d w, C.point d w = p := by
  obtain ⟨⟨d, w⟩, h⟩ := Quot.exists_rep p; exact ⟨d, w, h⟩

lemma paired (d : D) (w : Δ) (i : Fin 3) (h : w.weights i = 0) :
    C.point d w = C.point (C.across i d) w := Quot.sound (.seam d w i h)

@[expose]
def Walk (allowed : Fin 3 → Prop) :=
  Relation.EqvGen (fun c e : D ↦ ∃ i, allowed i ∧ C.across i c = e)

/-- **A chamber quotient identifies labels only across sides of zero weight.**

Glue equal-colored sides of standard triangles by matching their barycentric coordinates.
Two representatives define the same point exactly when their weight vectors agree and
one chamber label can be reached from the other using only sides opposite a vertex of
weight zero.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 10(a), printed p. 131. -/
lemma point_eq (d e : D) (w v : Δ) : C.point d w = C.point e v ↔
    w = v ∧ C.Walk (fun i ↦ w.weights i = 0) d e := by
  constructor
  · intro h
    have path := Quot.eqvGen_exact h
    let R (x y : Raw) := x.2 = y.2 ∧ C.Walk (fun i ↦ x.2.weights i = 0) x.1 y.1
    suffices R ⟨d, w⟩ ⟨e, v⟩ from this
    change Relation.EqvGen C.Join ⟨d, w⟩ ⟨e, v⟩ at path
    generalize ha : (⟨d, w⟩ : Raw) = x at path ⊢
    generalize hb : (⟨e, v⟩ : Raw) = y at path ⊢
    clear ha hb
    induction path with
    | rel a b h => cases h with | seam c w i hz => exact ⟨rfl, .rel _ _ ⟨i, hz, rfl⟩⟩
    | refl => exact ⟨rfl, .refl _⟩
    | symm a b _ ih => exact ⟨ih.1.symm, ih.1 ▸ (Relation.EqvGen.symm _ _ ih.2)⟩
    | trans a b c _ _ ab bc => exact ⟨ab.1.trans bc.1, .trans _ _ _ ab.2 (ab.1.symm ▸ bc.2)⟩
  · rintro ⟨rfl, path⟩
    induction path with
    | rel a b h => obtain ⟨i, h, rfl⟩ := h; exact C.paired a w i h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h k => exact h.trans k

def weights : C(C.Space, Δ) :=
  ⟨Quot.lift Sigma.snd (by rintro _ _ ⟨_, _, _, _⟩; rfl), continuous_quot_lift _
    (continuous_sigma fun _ ↦ continuous_id)⟩

lemma weights_point (d : D) (w : Δ) : C.weights (C.point d w) = w := by unfold weights point; rfl

-- A finite family of separating coordinates. A test vanishes when even one selected
-- coordinate vanishes; across all other sides its chamber-component label is unchanged.
open Classical in
def test (S : Finset (Fin 3)) (a : D) : C(C.Space, ℝ) := by
  let active (d : D) := C.Walk (fun i ↦ i ∉ S) a d
  let f (x : Raw) := if active x.1 then ∏ i ∈ S, x.2.weights i else 0
  have ok {x y} (p : C.Join x y) : f x = f y := by
    cases p with | seam d w i z =>
      by_cases hi : i ∈ S
      · have hz := Finset.prod_eq_zero hi z
        simp [f, hz]
      · have edge : C.Walk (fun j ↦ j ∉ S) d (C.across i d) := .rel _ _ ⟨i, hi, rfl⟩
        have h : active d ↔ active (C.across i d) :=
          ⟨fun v ↦ .trans _ _ _ v edge, fun v ↦ .trans _ _ _ v (.symm _ _ edge)⟩
        simp only [f, h]
  refine ⟨Quot.lift f (fun _ _ ↦ ok), continuous_quot_lift _ (continuous_sigma fun d ↦ ?_)⟩
  by_cases h : active d <;> simp only [f, h, ↓reduceIte] <;> fun_prop

open Classical in
lemma test_point (S : Finset (Fin 3)) (a d : D) (w : Δ) : C.test S a (C.point d w) =
    if C.Walk (fun i ↦ i ∉ S) a d then ∏ i ∈ S, w.weights i else 0 := by unfold test point; rfl

instance compact [Finite D] : CompactSpace C.Space := inferInstanceAs (CompactSpace (Quot _))

private def code (x : C.Space) : (Fin 3 → ℝ) × ((Finset (Fin 3) × D) → ℝ) :=
  (fun i ↦ (C.weights x).weights i, fun a ↦ C.test a.1 a.2 x)

private lemma embed [Finite D] : IsClosedEmbedding C.code := by
  apply Continuous.isClosedEmbedding
  · apply Continuous.prodMk <;> apply continuous_pi <;> intro i
    · exact (StdSimplex.continuous_weights_apply ℝ i).comp C.weights.continuous
    · exact (C.test i.1 i.2).continuous
  · intro x y he
    obtain ⟨a, w, rfl⟩ := C.reps x; obtain ⟨d, v, rfl⟩ := C.reps y
    have h := congrArg Prod.fst he
    have hw : w = v := by
      apply StdSimplex.ext; apply Finsupp.ext; intro i
      simpa only [code, weights_point] using congrFun h i
    subst v
    let S := w.weights.support
    have z := congrFun (congrArg Prod.snd he) (S, a)
    change C.test S a (C.point a w) = C.test S a (C.point d w) at z
    classical
    have refl : C.Walk (fun i ↦ i ∉ S) a a := .refl _
    rw [test_point, test_point, ite_eq_left refl] at z
    have nz : ∏ i ∈ S, w.weights i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ hi ↦ Finsupp.mem_support_iff.mp hi
    apply (C.point_eq ..).mpr; refine ⟨rfl, ?_⟩
    by_cases hd : C.Walk (fun i ↦ i ∉ S) a d
    · simpa only [S, Finsupp.notMem_support_iff] using hd
    · rw [ite_eq_right hd] at z; exact (nz z).elim

instance hausdorff [Finite D] : T2Space C.Space := C.embed.toIsEmbedding.t2Space
instance countableTopology [Finite D] : SecondCountableTopology C.Space :=
  C.embed.toIsEmbedding.secondCountableTopology

end Chambers
end TriangleSurface
