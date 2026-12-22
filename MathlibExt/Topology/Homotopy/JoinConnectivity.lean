/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.JoinCover
public import Mathlib.Topology.UnitInterval
import MathlibExt.Topology.Convenient.QuotientProduct
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Tactic.NormNum

/-! # Simple connectivity of the unreduced join -/
noncomputable section
open Set Function Topology
open scoped unitInterval
namespace JoinConnectivity

variable {X Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace J]

-- Work on an arbitrary quotient presentation; no model for the join is fixed here.
private structure Data (X Y J : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace J] where
  q : C(I × X × Y, J)
  quot : IsQuotientMap q
  fiber : ∀ a b, q a = q b ↔ a.1 = b.1 ∧
    (a.1 = 1 ∨ a.2.1 = b.2.1) ∧ (a.1 = 0 ∨ a.2.2 = b.2.2)

namespace Data
variable (D : Data X Y J)
private lemma time_ok : FactorsThrough (ContinuousMap.fst : C(I × X × Y, I)) D.q :=
  fun _ _ h ↦ ((D.fiber _ _).mp h).1
private def time : C(J, I) := D.quot.lift _ D.time_ok
@[simp] private lemma time_q (p : I × X × Y) : D.time (D.q p) = p.1 :=
  DFunLike.congr_fun (D.quot.lift_comp _ D.time_ok) p
private def low : Set J := {z | D.time z < 1}
private def high : Set J := {z | 0 < D.time z}
private lemma low_open : IsOpen D.low := isOpen_lt D.time.continuous continuous_const
private lemma high_open : IsOpen D.high := isOpen_lt continuous_const D.time.continuous
private lemma low_mem (t : I) (x : X) (y : Y) : D.q (t, x, y) ∈ D.low ↔ t < 1 := by
  change D.time (D.q _) < 1 ↔ _; rw [D.time_q]
private lemma high_mem (t : I) (x : X) (y : Y) : D.q (t, x, y) ∈ D.high ↔ 0 < t := by
  change 0 < D.time (D.q _) ↔ _; rw [D.time_q]
private lemma at_zero (x : X) (y y' : Y) : D.q (0, x, y) = D.q (0, x, y') :=
  (D.fiber ..).mpr ⟨rfl, Or.inr rfl, Or.inl rfl⟩
private lemma at_one (x x' : X) (y : Y) : D.q (1, x, y) = D.q (1, x', y) :=
  (D.fiber ..).mpr ⟨rfl, Or.inl rfl, Or.inr rfl⟩
private lemma res_quot {S : Set J} (ho : IsOpen S) : IsQuotientMap (D.q.restrictPreimage S) :=
  D.quot.restrictPreimage_isOpen ho
private lemma fst_ok : FactorsThrough
    (⟨fun a ↦ a.val.2.1, by fun_prop⟩ : C(D.q ⁻¹' D.low, X)) (D.q.restrictPreimage D.low) := by
  intro a b h; have he := (D.fiber ..).mp (congrArg Subtype.val h)
  exact he.2.1.resolve_left (D.low_mem .. |>.mp a.2).ne
private def fst : C(D.low, X) := (D.res_quot D.low_open).lift _ D.fst_ok
private lemma fst_at (a : ↥(D.q ⁻¹' D.low)) : D.fst (D.q.restrictPreimage D.low a) = a.val.2.1 :=
  DFunLike.congr_fun ((D.res_quot D.low_open).lift_comp _ D.fst_ok) a
private lemma snd_ok : FactorsThrough
    (⟨fun a ↦ a.val.2.2, by fun_prop⟩ : C(D.q ⁻¹' D.high, Y)) (D.q.restrictPreimage D.high) := by
  intro a b h; have he := (D.fiber ..).mp (congrArg Subtype.val h)
  exact he.2.2.resolve_left (D.high_mem .. |>.mp a.2).ne'
private def snd : C(D.high, Y) := (D.res_quot D.high_open).lift _ D.snd_ok
private lemma snd_at (a : ↥(D.q ⁻¹' D.high)) : D.snd (D.q.restrictPreimage D.high a) = a.val.2.2 :=
  DFunLike.congr_fun ((D.res_quot D.high_open).lift_comp _ D.snd_ok) a

-- Time-dependent changes of height descend along a product with the compact interval.
private def resTime (S : Set J) := (ContinuousMap.id I).prodMap (D.q.restrictPreimage S)
private def shiftRaw (S : Set J) (f : C(I × I, I)) : C(I × ↥(D.q ⁻¹' S), J) :=
  ⟨fun z ↦ D.q (f (z.1, z.2.val.1), z.2.val.2), by fun_prop⟩
private lemma shift_ok (S : Set J) (f : C(I × I, I))
    (fix₀ : ∀ s x y, D.q (0, x, y) ∈ S → f (s, 0) = 0)
    (fix₁ : ∀ s x y, D.q (1, x, y) ∈ S → f (s, 1) = 1) :
    FactorsThrough (D.shiftRaw S f) (D.resTime S) := by
  rintro ⟨s,⟨⟨t, x, y⟩, h⟩⟩ ⟨s',⟨⟨t', x', y'⟩,_⟩⟩ e
  obtain rfl : s = s' := congrArg (fun a : I × S ↦ a.1) e
  have he : D.q (t, x, y) = D.q (t', x', y') := congrArg (fun a : I × S ↦ a.2.val) e
  obtain ⟨rfl, hx, hy⟩ := (D.fiber ..).mp he
  apply (D.fiber ..).mpr; refine ⟨rfl,?_,?_⟩
  · rcases hx with ht | hxx; · change t = 1 at ht; subst t; exact Or.inl (fix₁ _ _ _ h)
    exact Or.inr hxx
  · rcases hy with ht | hyy; · change t = 0 at ht; subst t; exact Or.inl (fix₀ _ _ _ h)
    exact Or.inr hyy
private def shift {S : Set J} (hs : IsOpen S) (f : C(I × I, I))
    (fix₀ : ∀ s x y, D.q (0, x, y) ∈ S → f (s, 0) = 0)
    (fix₁ : ∀ s x y, D.q (1, x, y) ∈ S → f (s, 1) = 1) : C(I × S, J) :=
  (show IsQuotientMap (D.resTime S) from (D.res_quot hs).prodMap_right).lift _
    (D.shift_ok S f fix₀ fix₁)
private lemma shift_at {S : Set J} (hs : IsOpen S) (f : C(I × I, I)) (fix₀ fix₁) (s : I)
    (a : ↥(D.q ⁻¹' S)) :
    D.shift hs f fix₀ fix₁ (s, D.q.restrictPreimage S a) = D.q (f (s, a.val.1), a.val.2) :=
  DFunLike.congr_fun
    ((show IsQuotientMap (D.resTime S) from (D.res_quot hs).prodMap_right).lift_comp
      _ (D.shift_ok S f fix₀ fix₁)) (s, a)

private def toLeft : C(I × I, I) := ⟨fun z ↦ z.1 * z.2, by fun_prop⟩
private def toRight : C(I × I, I) := ⟨fun z ↦ σ (σ z.1 * σ z.2), by fun_prop⟩
private def leftEnd (y : Y) : C(D.low, J) := ⟨fun u ↦ D.q (0, D.fst u, y), by fun_prop⟩
private def rightEnd (x : X) : C(D.high, J) := ⟨fun v ↦ D.q (1, x, D.snd v), by fun_prop⟩
private def leftSlide (y : Y) : (D.leftEnd y).Homotopy (ContinuousMap.subtypeVal D.low) := by
  have f₀ (s : I) (x : X) (b : Y) (_ : D.q (0, x, b) ∈ D.low) : toLeft (s, 0) = 0 := mul_zero _
  have f₁ (s : I) (x : X) (b : Y) (h : D.q (1, x, b) ∈ D.low) : toLeft (s, 1) = 1 :=
    ((lt_irrefl _) ((D.low_mem ..).mp h)).elim
  refine ⟨D.shift D.low_open toLeft f₀ f₁,?_,?_⟩
  · intro u; obtain ⟨a, rfl⟩ := (D.res_quot D.low_open).surjective u
    change D.shift _ _ _ _ (0,_) = D.q (0, D.fst _, y)
    rw [D.shift_at, D.fst_at]; change D.q (0 * _,_) = _; rw [zero_mul]; exact D.at_zero ..
  · intro u; obtain ⟨a, rfl⟩ := (D.res_quot D.low_open).surjective u
    change D.shift _ _ _ _ (1,_) = D.q _; rw [D.shift_at]; change D.q (1 * _,_) = _; rw [one_mul]
private def rightSlide (x : X) : (ContinuousMap.subtypeVal D.high).Homotopy (D.rightEnd x) := by
  have f₀ (s : I) (a : X) (y : Y) (h : D.q (0, a, y) ∈ D.high) : toRight (s, 0) = 0 :=
    ((lt_irrefl _) ((D.high_mem ..).mp h)).elim
  have f₁ (s : I) (a : X) (y : Y) (_ : D.q (1, a, y) ∈ D.high) : toRight (s, 1) = 1 := by
    change σ (_ * σ 1) = 1; simp
  refine ⟨D.shift D.high_open toRight f₀ f₁,?_,?_⟩
  · intro v; obtain ⟨a, rfl⟩ := (D.res_quot D.high_open).surjective v
    change D.shift _ _ _ _ (0,_) = D.q _; rw [D.shift_at]
    change D.q (σ (σ 0 * σ a.val.1), a.val.2) = _; simp
  · intro v; obtain ⟨a, rfl⟩ := (D.res_quot D.high_open).surjective v
    change D.shift _ _ _ _ (1,_) = D.q (1, x, D.snd _); rw [D.shift_at, D.snd_at]
    change D.q (σ (σ 1 * σ a.val.1), a.val.2) = _; simp only [unitInterval.symm_one, zero_mul,
      unitInterval.symm_zero]; exact D.at_one ..

-- The low chart slides to X and then along join segments to the chosen point of Y.
-- These are contractions in J, not contractions in the charts themselves.
private def lowNull (a : X) (b : Y) : (ContinuousMap.subtypeVal D.low).Homotopy
    (ContinuousMap.const _ (D.q (1, a, b))) :=
  (D.leftSlide b).symm.trans
    { toFun := fun p ↦ D.q (p.1, D.fst p.2, b)
      continuous_toFun := by fun_prop
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ D.at_one .. }
private def highNull (a : X) (b : Y) : (ContinuousMap.subtypeVal D.high).Homotopy
    (ContinuousMap.const _ (D.q (0, a, b))) :=
  (D.rightSlide a).trans
    { toFun := fun p ↦ D.q (σ p.1, a, D.snd p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun _ ↦ by simp only [unitInterval.symm_zero]; rfl
      map_one_left := fun _ ↦ by simp only [unitInterval.symm_one]; exact D.at_zero .. }

-- Each right-end component meets the middle slice; paths in X remove the left coordinate
-- inside the overlap without requiring paths between arbitrary points of Y.
private def middle : I := ⟨1/2, by norm_num⟩
private def slice (a : X) : C(Y, ↥(D.low ∩ D.high)) where
  toFun y := ⟨D.q (middle, a, y), (D.low_mem ..).mpr (by change (1/2 : ℝ) < 1; norm_num),
    (D.high_mem ..).mpr (by change (0 : ℝ) < 1/2; norm_num)⟩
  continuous_toFun := by fun_prop
private lemma meets (a : X) (v : D.high) :
    ∃ w : ↥(D.low ∩ D.high), Joined (⟨w.val, w.2.2⟩ : D.high) v := by
  obtain ⟨⟨⟨t, x, y⟩, h⟩, rfl⟩ := (D.res_quot D.high_open).surjective v
  let band (u : X) : C(Ioc (0 : ℝ) 1, D.high) :=
    ⟨fun s ↦ ⟨D.q (⟨s.val, s.2.1.le, s.2.2⟩, u, y),(D.high_mem ..).mpr s.2.1⟩, by fun_prop⟩
  let : PathConnectedSpace (Ioc (0 : ℝ) 1) := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioc ..).isPathConnected ⟨1, by norm_num⟩)
  let half : Ioc (0 : ℝ) 1 := ⟨1/2, by norm_num⟩
  let top : Ioc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let s : Ioc (0 : ℝ) 1 := ⟨t.val,(D.high_mem ..).mp h, t.2.2⟩
  have p := (PathConnectedSpace.joined half top).map (band a).continuous
  have q := (PathConnectedSpace.joined top s).map (band x).continuous
  have e : band a top = band x top := Subtype.ext (D.at_one ..)
  exact ⟨D.slice a y, p.trans (e ▸ q)⟩

private lemma to_slice [PathConnectedSpace X] (a : X) (z : ↥(D.low ∩ D.high)) :
    Joined z (D.slice a (D.snd ⟨z.val, z.2.2⟩)) := by
  obtain ⟨⟨⟨t, x, y⟩, h⟩, rfl⟩ := D.quot.restrictPreimage_isOpen
    (D.low_open.inter D.high_open) |>.surjective z
  have h₁ : D.q (t, x, y) ∈ D.low := h.1
  have h₂ : D.q (t, x, y) ∈ D.high := h.2
  have e := D.snd_at (⟨(t, x, y), h₂⟩ : ↥(D.q ⁻¹' D.high))
  change Joined (⟨D.q (t, x, y), h⟩ : ↥(D.low ∩ D.high)) (D.slice a (D.snd ⟨_, h₂⟩))
  change D.snd ⟨D.q (t, x, y), h₂⟩ = y at e; rw [e]
  let f : C((Ioo (0 : ℝ) 1) × X, ↥(D.low ∩ D.high)) := ⟨fun p ↦
    ⟨D.q (⟨p.1.val, p.1.2.1.le, p.1.2.2.le⟩, p.2, y),(D.low_mem ..).mpr p.1.2.2,
      (D.high_mem ..).mpr p.1.2.1⟩, by fun_prop⟩
  let : PathConnectedSpace (Ioo (0 : ℝ) 1) := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioo ..).isPathConnected ⟨1/2, by norm_num⟩)
  let s : Ioo (0 : ℝ) 1 := ⟨t.val,(D.high_mem ..).mp h₂,(D.low_mem ..).mp h₁⟩
  let half : Ioo (0 : ℝ) 1 := ⟨1/2, by norm_num⟩
  exact (PathConnectedSpace.joined (s, x) (half, a)).map f.continuous
include D in
private lemma simply [PathConnectedSpace X] [Nonempty Y] : SimplyConnectedSpace J := by
  let a := Classical.arbitrary X; let b := Classical.arbitrary Y
  have cover : D.low ∪ D.high = univ := eq_univ_of_forall fun z ↦ by
    by_cases h : D.time z < 1
    · exact Or.inl h
    · exact Or.inr (lt_of_lt_of_le zero_lt_one (le_of_not_gt h))
  apply open_cover _ _ D.low_open D.high_open cover _ _ (D.lowNull a b) (D.highNull a b) (D.meets a)
  intro x y joined
  have p := (joined.map D.snd.continuous).map (D.slice a).continuous
  exact (D.to_slice a x).trans (p.trans (D.to_slice a y).symm)

private def flip : Data Y X J := by
  let e := unitInterval.symmHomeomorph.prodCongr (Homeomorph.prodComm Y X)
  refine ⟨D.q.comp (ContinuousMap.ofClass e), D.quot.comp e.isQuotientMap, ?_⟩
  rintro ⟨s, y, x⟩ ⟨t, z, w⟩
  change D.q (σ s, x, y) = D.q (σ t, w, z) ↔ _
  rw [D.fiber]; simp only [unitInterval.symm_inj, unitInterval.symm_eq_one,
    unitInterval.symm_eq_zero]; tauto

end Data

/-- **Joining a path-connected space to any nonempty space gives a simply connected space.**
Give the join the quotient topology from the product cylinder. At height zero it retains
only the first coordinate, at height one only the second, and in between both. If the
first or the second factor is path-connected, no connectedness of the other is needed.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 21, p. 55; Chapter 0, p. 9 for the join quotient. -/
public theorem simply_connected [Nonempty X] [Nonempty Y]
    (h : PathConnectedSpace X ∨ PathConnectedSpace Y) (q : C(I × X × Y, J))
    (hq : IsQuotientMap q) (fiber : ∀ a b, q a = q b ↔ a.1 = b.1 ∧
      (a.1 = 1 ∨ a.2.1 = b.2.1) ∧ (a.1 = 0 ∨ a.2.2 = b.2.2)) : SimplyConnectedSpace J := by
  let D := Data.mk q hq fiber
  rcases h with h | h
  · exact D.simply
  · exact D.flip.simply
end JoinConnectivity
end
