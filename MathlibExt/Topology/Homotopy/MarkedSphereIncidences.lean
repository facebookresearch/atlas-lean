/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.CompactOpen
public import Mathlib.Tactic

/-! # Moving the endpoints of the intervals in a marked graph of spheres -/
public noncomputable section

open Function Set Topology Metric ContinuousMap
namespace MarkedSphereGraph
local notation "I" => unitInterval
local notation "S" => sphere (0:EuclideanSpace ℝ (Fin 3)) 1
variable {L J : Type} {E : Set (L × J)}

-- The cover supplies joint surjectivity. Together with pasting it gives the universal
-- property of attaching one closed interval per incidence, with no extra identifications.
/-- A presentation of a space `Y` by round two-spheres (`sheet`), points (`hub`) and intervals
(`edge`). Each interval runs from the marked point `m e` of its sheet to its junction (`ends`),
every point of `Y` lies on a sheet, a hub or an interval (`cover`), and every compatible family
of continuous maps on these pieces extends to a continuous map on `Y` (`paste`). -/
structure Presentation (E : Set (L × J)) (m : E → S) (Y : Type)
    [TopologicalSpace Y] where
  sheet : L → C(S, Y)
  hub : J → Y
  edge : E → C(I, Y)
  ends : ∀ e, edge e 0 = sheet e.val.1 (m e) ∧ edge e 1 = hub e.val.2
  cover : ∀ y, (∃ i x, sheet i x = y) ∨ (∃ j, hub j = y) ∨ ∃ e t, edge e t = y
  paste :
    ∀ (Z : Type) [TopologicalSpace Z] (s : L → C(S, Z)) (j : J → Z) (a : E → C(I, Z)),
      (∀ e, a e 0 = s e.val.1 (m e) ∧ a e 1 = j e.val.2) →
        ∃ f : C(Y, Z),
          (∀ i x, f (sheet i x) = s i x) ∧
            (∀ p, f (hub p) = j p) ∧ ∀ e t, f (edge e t) = a e t

namespace Presentation
variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {m m' : E → S}
  (P : Presentation E m Y) (Q : Presentation E m' Y') (p : ∀ e, Path (m e) (m' e))

private def edgePath (e : E) : Path (P.sheet e.val.1 (m e)) (P.hub e.val.2) :=
  ⟨P.edge e, (P.ends e).1, (P.ends e).2⟩

private def detour (e : E) : Path (Q.sheet e.val.1 (m e)) (Q.hub e.val.2) :=
  ((p e).map (Q.sheet e.val.1).continuous).trans (edgePath Q e)

private lemma transferData :
    ∃ f : C(Y, Y'),
      (∀ i x, f (P.sheet i x) = Q.sheet i x) ∧
        (∀ j, f (P.hub j) = Q.hub j) ∧ ∀ e t, f (P.edge e t) = detour Q p e t :=
  P.paste _ Q.sheet Q.hub (fun e ↦ (detour Q p e).toContinuousMap)
    (fun e ↦ ⟨(detour Q p e).source, (detour Q p e).target⟩)

private def transfer : C(Y, Y') :=
  (transferData P Q p).choose

private lemma onSheet (i : L) (x : S) : transfer P Q p (P.sheet i x) = Q.sheet i x :=
  (transferData P Q p).choose_spec.1 i x

private lemma onHub (j : J) : transfer P Q p (P.hub j) = Q.hub j :=
  (transferData P Q p).choose_spec.2.1 j

private lemma onEdge (e : E) (t : I) : transfer P Q p (P.edge e t) = detour Q p e t :=
  (transferData P Q p).choose_spec.2.2 e t

private lemma turn_back {Z : Type} [TopologicalSpace Z] {a b c : Z} (u : Path a b)
    (r : Path a c) : (u.trans (u.symm.trans r)).Homotopic r :=
  (Path.Homotopic.trans_assoc ..).symm.trans
    (((Path.Homotopic.trans_symm u).hcomp (Path.Homotopic.refl r)).trans
      (Path.Homotopic.refl_trans r))

private lemma composite (e : E) (t : I) :
    transfer Q P (fun e ↦ (p e).symm) (transfer P Q p (P.edge e t)) =
      let u := (p e).map (P.sheet e.val.1).continuous
      (u.trans (u.symm.trans (edgePath P e))) t := by
  rw [onEdge]
  change
    transfer Q P _ ((((p e).map (Q.sheet e.val.1).continuous).trans (edgePath Q e)) t) =
      (_ : Path _ _) t
  rw [Path.trans_apply, Path.trans_apply]; split_ifs
  · exact onSheet Q P _ _ _
  · exact onEdge Q P _ e _

private lemma roundtrip :
    ((transfer Q P (fun e ↦ (p e).symm)).comp (transfer P Q p)).Homotopic
      (ContinuousMap.id Y) := by
  let u (e : E) := (p e).map (P.sheet e.val.1).continuous
  let H (e : E) := (turn_back (u e) (edgePath P e)).some
  let a (e : E) : C(I, C(I, Y)) :=
    ((H e).toContinuousMap.comp ContinuousMap.prodSwap).curry
  let s (i : L) : C(S, C(I, Y)) :=
    ⟨fun x ↦ ContinuousMap.const I (P.sheet i x), by fun_prop⟩
  let j (v : J) : C(I, Y) := .const I (P.hub v)
  have b (e : E) : a e 0 = s e.val.1 (m e) ∧ a e 1 = j e.val.2 := by
    constructor <;> apply ContinuousMap.ext <;> intro t
    · exact (H e).source t
    · exact (H e).target t
  obtain ⟨G, gs, gj, ge⟩ := P.paste _ s j a b
  refine
    ⟨{ toContinuousMap := G.uncurry.comp ContinuousMap.prodSwap, map_zero_left := ?_,
        map_one_left := ?_ }⟩
  · intro y; rcases P.cover y with ⟨i, x, rfl⟩ | ⟨k, rfl⟩ | ⟨e, t, rfl⟩
    · change G (P.sheet i x) 0 = transfer Q P _ (transfer P Q p (P.sheet i x))
      rw [gs, onSheet, onSheet]; rfl
    · change G (P.hub k) 0 = transfer Q P _ (transfer P Q p (P.hub k))
      rw [gj, onHub, onHub]; rfl
    · change G (P.edge e t) 0 = _; rw [ge]
      exact ((H e).map_zero_left t).trans (composite P Q p e t).symm
  · intro y; rcases P.cover y with ⟨i, x, rfl⟩ | ⟨k, rfl⟩ | ⟨e, t, rfl⟩
    · change G (P.sheet i x) 1 = _; rw [gs]; rfl
    · change G (P.hub k) 1 = _; rw [gj]; rfl
    · change G (P.edge e t) 1 = _; rw [ge]; exact (H e).map_one_left t

/-- **Moving sphere marks along paths preserves the incidence homotopy type.**

In two interval presentations of the same bipartite incidence system, choose a path on each
sheet from its old attachment point to its new one. There is a homotopy equivalence preserving
the parametrized sheets and the hubs. Each old interval traverses its chosen path on the new
sheet and then the new interval. The marks need not be distinct.

Source: Derived toward A. Hatcher, [Algebraic
Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author's online edition, PDF dated 26 October 2022, Chapter 0, Exercise 21, printed p. 19. -/
lemma change_marks :
    ∃ f : Y ≃ₕ Y',
      (∀ i x, f (P.sheet i x) = Q.sheet i x) ∧
        (∀ j, f (P.hub j) = Q.hub j) ∧
          ∀ e t,
            f (P.edge e t) =
              (((p e).map (Q.sheet e.val.1).continuous).trans
                  ⟨Q.edge e, (Q.ends e).1, (Q.ends e).2⟩)
                t := by
  let b := fun e ↦ (p e).symm
  have h : (fun e ↦ (b e).symm) = p := by funext e; exact (p e).symm_symm
  refine
    ⟨⟨transfer P Q p, transfer Q P b, roundtrip P Q p, ?_⟩, onSheet P Q p, onHub P Q p,
      onEdge P Q p⟩
  simpa only [h] using roundtrip Q P b

end Presentation

namespace IntervalModel
variable {L J : Type} (E : Set (L × J)) (m : E → S)

/-- The disjoint pieces of the interval model: a two-sphere for each sheet, a point for each
junction and a unit interval for each incidence. -/
abbrev Pieces (E : Set (L × J)) :=
  (Σ _ : L, S) ⊕ ((Σ _ : J, Unit) ⊕ (Σ _ : E, I))

inductive Endpoint : Pieces E → Pieces E → Prop
  | start (e : E) : Endpoint (.inr (.inr ⟨e, 0⟩)) (.inl ⟨e.val.1, m e⟩)
  | finish (e : E) : Endpoint (.inr (.inr ⟨e, 1⟩)) (.inr (.inl ⟨e.val.2, ()⟩))

/-- The interval model: the quotient of `Pieces` that glues the start of each interval to the marked
point of its sheet and its end to its junction, with the quotient topology. -/
@[expose]
def space : Type :=
  Quot (Endpoint E m)

instance instTopology : TopologicalSpace (space E m) :=
  inferInstanceAs (TopologicalSpace (Quot (Endpoint E m)))

private def put : C(Pieces E, space E m) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

private def sh (i : L) : C(S, space E m) :=
  (put E m).comp ⟨fun x ↦ .inl ⟨i, x⟩, continuous_inl.comp continuous_sigmaMk⟩

private def atHub (j : J) : space E m :=
  put E m (.inr (.inl ⟨j, ()⟩))

private def arc (e : E) : C(I, space E m) :=
  (put E m).comp
    ⟨fun t ↦ .inr (.inr ⟨e, t⟩),
      continuous_inr.comp (continuous_inr.comp continuous_sigmaMk)⟩

/-- The interval model as a `Presentation`. -/
def model : Presentation E m (space E m) where
  sheet := sh E m
  hub := atHub E m
  edge := arc E m
  ends e := ⟨Quot.sound (Endpoint.start e), Quot.sound (Endpoint.finish e)⟩
  cover y := by
    obtain ⟨z, rfl⟩ := Quot.exists_rep y
    rcases z with ⟨i, x⟩ | ⟨j, ⟨⟩⟩ | ⟨e, t⟩
    · exact .inl ⟨i, x, rfl⟩
    · exact .inr (.inl ⟨j, rfl⟩)
    · exact .inr (.inr ⟨e, t, rfl⟩)
  paste Z _ s j a w := by
    let r : C(Pieces E, Z) :=
      ⟨Sum.elim (fun v ↦ s v.1 v.2) (Sum.elim (fun v ↦ j v.1) (fun v ↦ a v.1 v.2)),
        (continuous_sigma (fun i ↦ (s i).continuous)).sumElim
          ((continuous_sigma
                (fun v : J ↦
                  (continuous_const : Continuous (fun _ : Unit ↦ j v)))).sumElim
            (continuous_sigma (fun e ↦ (a e).continuous)))⟩
    have h : ∀ x y : Pieces E, Endpoint E m x y → r x = r y := by
      intro x y l
      cases l with
      | start e => exact (w e).1
      | finish e => exact (w e).2
    let f : C(space E m, Z) :=
      ⟨Quot.lift r (fun _ _ u ↦ h _ _ u), continuous_quot_lift _ r.continuous⟩
    exact ⟨f, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

end IntervalModel

end MarkedSphereGraph
