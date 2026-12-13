/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Basic
import MathlibExt.Topology.Homotopy.VanKampen
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-! # Two open subsets contractible in their union -/
noncomputable section
open Set Function CategoryTheory
open MathlibExt.Topology.Homotopy.VanKampenWanted
namespace JoinConnectivity

private def track {X T : Type*} [TopologicalSpace X] [TopologicalSpace T] {f : C(T, X)} {c : X}
    (h : f.Homotopy (ContinuousMap.const T c)) (z : T) :
    FundamentalGroupoid.mk (f z) ⟶ FundamentalGroupoid.mk c := .mk (h.evalAt z)
private lemma natural {X T : Type*} [TopologicalSpace X] [TopologicalSpace T] {f : C(T, X)} {c : X}
    (h : f.Homotopy (ContinuousMap.const T c)) {a b : T} (p : Path a b) :
    (FundamentalGroupoid.map f).map (Path.Homotopic.Quotient.mk p) ≫ track h b = track h a := by
  have eq := (FundamentalGroupoidFunctor.homotopicMapsNatIso h).naturality
    (X := FundamentalGroupoid.mk a) (Y := FundamentalGroupoid.mk b) (Path.Homotopic.Quotient.mk p)
  have k : (FundamentalGroupoid.map (ContinuousMap.const T c)).map (Path.Homotopic.Quotient.mk p) =
      𝟙 (FundamentalGroupoid.mk c) := by
    change Path.Homotopic.Quotient.mk (p.map continuous_const) = .mk (Path.refl c)
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
  rw [k] at eq; exact eq.trans (Category.comp_id (track h a))

private lemma difference {C : Type*} [Groupoid C] {a b c d : C} (f : a ⟶ b)
    (u : b ⟶ c) (v : b ⟶ d) : inv (f ≫ v) ≫ f ≫ u = inv v ≫ u := by simp
private def via {X : Type*} [TopologicalSpace X] {c : X}
    (a : ∀ x, FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk c) :
    FundamentalGroupoid X ⥤ FundamentalGroupoid X where
  obj := id
  map {x y} _ := a x.as ≫ inv (a y.as)
  map_id _ := by simp
  map_comp _ _ := by simp

/-- **Simple connectivity from nullhomotopic inclusions and a bijection on path components.**
Let two open subsets cover a space. Suppose each inclusion in the space is nullhomotopic.
If inclusion of their intersection in the second open set induces a bijection on path
components, the whole space is simply connected. Neither open subset need be contractible
as a space.

Source: Derived for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 21, p. 55. -/
public theorem open_cover {J : Type*} [TopologicalSpace J] (U V : Set J)
    (hU : IsOpen U) (hV : IsOpen V) (cov : U ∪ V = univ) (c d : J)
    (hu : (ContinuousMap.subtypeVal U).Homotopy (ContinuousMap.const U c))
    (hv : (ContinuousMap.subtypeVal V).Homotopy (ContinuousMap.const V d))
    (meets : ∀ v : V, ∃ w : ↥(U ∩ V), Joined (⟨w.val, w.2.2⟩ : V) v)
    (separates : ∀ a b : ↥(U ∩ V), Joined (⟨a.val, a.2.2⟩ : V) ⟨b.val, b.2.2⟩ → Joined a b) :
    SimplyConnectedSpace J := by
  classical
  let l := inclusionInterLeft U V
  let r := inclusionInterRight U V
  -- Comparing the two contraction tracks gives one arrow d → c per component of the overlap.
  let δ (w : ↥(U ∩ V)) := inv (track hv (r w)) ≫ track hu (l w)
  have same {a b : ↥(U ∩ V)} (h : Joined a b) : δ a = δ b := by
    obtain ⟨p⟩ := h
    let f : FundamentalGroupoid.mk a.val ⟶ FundamentalGroupoid.mk b.val :=
      .mk (p.map continuous_subtype_val)
    have hl : f ≫ track hu (l b) = track hu (l a) := natural hu (p.map l.continuous)
    have hr : f ≫ track hv (r b) = track hv (r a) := natural hv (p.map r.continuous)
    dsimp only [δ]; rw [← hl, ← hr]; exact difference f _ _
  -- Transfer that arrow to the corresponding component of V, so both tracks end at c.
  choose w hw using meets
  let zV (v : V) := track hv v ≫ δ (w v)
  have agree (x : ↥(U ∩ V)) : zV (r x) = track hu (l x) := by
    have eq := same (separates (w (r x)) x (hw (r x)))
    dsimp only [zV]; rw [eq]
    exact IsIso.hom_inv_id_assoc (track hv (r x)) (track hu (l x))
  let other (x : J) (hx : x ∉ U) : x ∈ V :=
    ((Set.ext_iff.mp cov x).mpr trivial).resolve_left hx
  let a (x : J) : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk c :=
    if hx : x ∈ U then track hu ⟨x, hx⟩ else zV ⟨x, other x hx⟩
  have left (x : U) : a x.val = track hu x := by simp [a, x.2]; rfl
  have right (x : V) : a x.val = zV x := by
    by_cases hx : x.val ∈ U
    · exact (left ⟨x.val, hx⟩).trans (agree ⟨x.val, hx, x.2⟩).symm
    · simp [a, hx]; rfl
  let LU := FundamentalGroupoid.map (inclusionSub U)
  let RV := FundamentalGroupoid.map (inclusionSub V)
  have one : LU ⋙ via a = LU := by
    refine Functor.hext (fun _ ↦ rfl) ?_; rintro ⟨x⟩ ⟨y⟩ p
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    apply heq_of_eq
    change a x.val ≫ inv (a y.val) = _
    rw [left, left, ← natural hu p]; exact (IsIso.comp_inv_eq (track hu y)).2 rfl
  have two : RV ⋙ via a = RV := by
    refine Functor.hext (fun _ ↦ rfl) ?_; rintro ⟨x⟩ ⟨y⟩ p
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    apply heq_of_eq
    have j := Joined.trans (⟨p⟩ : Joined x y) (hw y).symm
    have eq := same (separates (w x) (w y) ((hw x).trans j))
    change a x.val ≫ inv (a y.val) = _
    rw [right, right]; dsimp only [zV]; rw [eq, ← natural hv p]
    exact (IsIso.comp_inv_eq (track hv y ≫ δ (w y))).2 (Category.assoc ..)
  -- The identity and the functor routing every arrow through c agree on both charts.
  have vk := (seifert_vanKampen_fundamentalGroupoid_universalProperty hU hV cov LU RV
    (by rw [← FundamentalGroupoid.map_comp, ← FundamentalGroupoid.map_comp]; rfl)).2
  have E : via a = 𝟭 _ := vk.unique ⟨one, two⟩ ⟨rfl, rfl⟩
  apply simply_connected_iff_paths_homotopic.mpr
  refine ⟨⟨⟨c⟩, fun x y ↦ ⟨((a x ≫ inv (a y) : FundamentalGroupoid.mk x ⟶
    FundamentalGroupoid.mk y) : Path.Homotopic.Quotient x y).out⟩⟩, fun x y ↦ ⟨fun p q ↦ ?_⟩⟩
  have val (k : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) :
      a x ≫ inv (a y) = k := eq_of_heq (Functor.hcongr_hom E k)
  exact (val p).symm.trans (val q)

end JoinConnectivity
end
