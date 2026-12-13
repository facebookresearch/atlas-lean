/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.AxisPowerTorus
public import Mathlib.Topology.Homotopy.Basic
import MathlibExt.Topology.Convenient.QuotientProduct
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Tactic

/-! # The punctured two-cell and the coordinate frame -/
noncomputable section
open Set Metric Topology Function
open scoped unitInterval
namespace AxisPowerTorus
local notation "axes" => CyclicWedgeCover.base (0 : UnitAddCircle)

private def turn (a : ℝ) : UnitAddCircle := (((a + 1) / 2 : ℝ) : UnitAddCircle)
private lemma unit_bound (v : closedBall (0 : ℝ × ℝ) 1) : |v.val.1| ≤ 1 ∧ |v.val.2| ≤ 1 :=
  max_le_iff.mp (mem_closedBall_zero_iff.mp v.2)
private lemma zero_turn {s : ℝ} (h : |s| ≤ 1) : turn s = 0 ↔ |s| = 1 := by
  have ⟨l, r⟩ := abs_le.mp h
  rcases eq_or_lt_of_le r with rfl | lt
  · norm_num [turn, AddCircle.coe_period]
  · have h' : (s+1)/2 ∈ Ico (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [turn, AddCircle.coe_eq_zero_iff_of_mem_Ico h', abs_eq zero_le_one]
    constructor
    · intro k; right; linarith
    · rintro (k | k) <;> linarith
private lemma turn_eq {s t : ℝ} (hs : |s| < 1) (ht : |t| < 1) (e : turn s = turn t) : s = t := by
  obtain ⟨ls, rs⟩ := abs_lt.mp hs; obtain ⟨lt, rt⟩ := abs_lt.mp ht
  have h := AddCircle.injOn_coe_Ico (1:ℝ) 0 (x₁ := (s+1)/2) (x₂ := (t+1)/2)
    (by constructor <;> linarith) (by constructor <;> linarith) e
  linarith
private def square : C(closedBall (0 : ℝ × ℝ) 1, UnitAddCircle × UnitAddCircle) :=
  ⟨fun v ↦ (turn v.val.1, turn v.val.2), by unfold turn; fun_prop⟩
private lemma edge (v) : square v ∈ axes ↔ ‖v.val‖ = 1 := by
  obtain ⟨ha, hb⟩ := unit_bound v
  change (turn v.val.1 = 0 ∨ turn v.val.2 = 0) ↔ max |v.val.1| |v.val.2| = 1
  rw [or_comm, zero_turn hb, zero_turn ha, max_eq_iff]
  constructor
  · rintro (h|h)
    · exact Or.inr ⟨h, ha.trans_eq h.symm⟩
    · exact Or.inl ⟨h, hb.trans_eq h.symm⟩
  · tauto
private lemma square_unique {a b} (h : square a ∉ axes) (e : square a = square b) : a = b := by
  have lt (x) (h : square x ∉ axes) :=
    lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) (mt (edge x).mpr h)
  have h' : square b ∉ axes := e ▸ h
  obtain ⟨l, r⟩ := max_lt_iff.mp (lt a h); obtain ⟨l', r'⟩ := max_lt_iff.mp (lt b h')
  exact Subtype.ext (Prod.ext (turn_eq l l' (congrArg Prod.fst e)) (turn_eq r r'
    (congrArg Prod.snd e)))
private lemma onto_square : Surjective square := by
  rintro ⟨x, y⟩; obtain ⟨a, ha, ea⟩ := AddCircle.eq_coe_Ico x
  obtain ⟨b, hb, eb⟩ := AddCircle.eq_coe_Ico y
  have bound {u : ℝ} (h : u ∈ Ico (0:ℝ) 1) : |2*u-1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  refine ⟨⟨(2*a-1, 2*b-1), mem_closedBall_zero_iff.mpr (max_le (bound ha) (bound hb))⟩, ?_⟩
  apply Prod.ext <;> simpa [square, turn] using ‹_›

public def center : UnitAddCircle × UnitAddCircle := (turn 0, turn 0)
public theorem center_eq : center = (((1/2 : ℝ) : UnitAddCircle), ((1/2 : ℝ) : UnitAddCircle)) := by
  unfold center turn; norm_num
public theorem center_off : center ∉ axes := by
  have ne := mt (zero_turn (s := 0) (by norm_num)).mp (by norm_num)
  exact fun h ↦ h.elim ne ne
private def origin : closedBall (0 : ℝ × ℝ) 1 := ⟨0, by simp⟩
private def cell (m n : ℕ) := (project m n).comp square
private def puncture (m n : ℕ) : Set (Space m n) := {project m n center}ᶜ
private lemma removed (m n : ℕ) (v) : cell m n v ∈ puncture m n ↔ v.val ≠ 0 := by
  change (project m n (square v) ≠ project m n center) ↔ _; apply not_congr; constructor
  · intro e; have eq := ((project_eq ..).mp e).resolve_right (fun k ↦ center_off k.2.1)
    exact congrArg Subtype.val (square_unique (a := origin) center_off eq.symm).symm
  · intro e; have h : v = origin := Subtype.ext e; subst v; rfl
private lemma puncture_open (m n : ℕ) : IsOpen (puncture m n) := by
  have Q :=
    (quotient_map m n).comp (IsQuotientMap.of_surjective_continuous onto_square square.continuous)
  apply Q.isOpen_preimage.mp
  change IsOpen ((cell m n) ⁻¹' puncture m n)
  rw [show (cell m n) ⁻¹' puncture m n = (Subtype.val ⁻¹' {0}ᶜ) from Set.ext (removed m n)]
  exact isClosed_singleton.isOpen_compl.preimage continuous_subtype_val
private def rest (m n : ℕ) := (cell m n).restrictPreimage (puncture m n)
private lemma restQ (m n : ℕ) : IsQuotientMap (rest m n) :=
  let h := IsQuotientMap.of_surjective_continuous onto_square square.continuous
  ((quotient_map m n).comp h).restrictPreimage_isOpen (puncture_open m n)
-- Radial motion on a punctured square is stationary along its entire boundary,
-- so it respects both edge identifications even when several edges meet at the vertex.
private def scale (s : I) (v : ℝ × ℝ) := 1 - s.val + s.val / ‖v‖
private lemma scale_pos (s : I) {v : ℝ × ℝ} (h : v ≠ 0) : 0 < scale s v := by
  unfold scale; by_cases e : s = 0
  · subst s; simp
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr s.2.2) (div_pos (lt_of_le_of_ne s.2.1
      (fun eq ↦ e (Subtype.ext eq.symm))) (norm_pos_iff.mpr h))
private lemma norm_move (s : I) {v : ℝ × ℝ} (h : v ≠ 0) :
    ‖scale s v • v‖ = (1 - s.val) * ‖v‖ + s.val := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (scale_pos s h), scale, add_mul, div_mul_cancel₀ _
    (norm_ne_zero_iff.mpr h)]
private def move (m n : ℕ) (s : I) (x : (cell m n) ⁻¹' puncture m n) :
    (cell m n) ⁻¹' puncture m n := by
  have nz := (removed m n _).mp x.2
  let v : closedBall (0:ℝ × ℝ) 1 := ⟨scale s x.val.val • x.val.val, mem_closedBall_zero_iff.mpr (by
    rw [norm_move s nz]
    nlinarith [mul_nonneg (sub_nonneg.mpr s.2.2) (sub_nonneg.mpr
      (mem_closedBall_zero_iff.mp x.val.2))])⟩
  exact ⟨v, (removed ..).mpr (smul_ne_zero (scale_pos s nz).ne' nz)⟩
private lemma fixed (m n : ℕ) (s : I) (x : (cell m n) ⁻¹' puncture m n)
    (h : ‖x.val.val‖ = 1) : move m n s x = x := by
  apply Subtype.ext; apply Subtype.ext; change scale s x.val.val • _ = _
  rw [show scale s x.val.val = 1 by unfold scale; rw [h]; ring, one_smul]
private def moving (m n : ℕ) : C(I × ↥(cell m n ⁻¹' puncture m n), puncture m n) :=
  (rest m n).comp ⟨fun p ↦ move m n p.1 p.2, by
    apply Continuous.subtype_mk; apply Continuous.subtype_mk
    have ne (x : I × ↥((cell m n) ⁻¹' puncture m n)) : ‖x.2.val.val‖ ≠ 0 :=
      norm_ne_zero_iff.mpr ((removed ..).mp x.2.2)
    unfold scale; fun_prop (disch := first | exact ne | exact ne _)⟩
private def time (m n : ℕ) := (ContinuousMap.id I).prodMap (rest m n)
private lemma timeQ (m n : ℕ) : IsQuotientMap (time m n) := (restQ m n).prodMap_right
private lemma compatible (m n : ℕ) : FactorsThrough (moving m n) (time m n) := by
  rintro ⟨s, x⟩ ⟨t, y⟩ e; obtain rfl : s = t := congrArg Prod.fst e
  have eq : project m n (square x.val) = project m n (square y.val) :=
    congrArg (fun z : I × puncture m n ↦ z.2.val) e
  by_cases h : x = y; · rw [h]
  have boundary {x y : (cell m n) ⁻¹' puncture m n} (ne : x ≠ y) (eq : project m n
    (square x.val) = project m n (square y.val)) : ‖x.val.val‖ = 1 := by
    by_contra hn; have off := mt (edge x.val).mp hn
    have same := ((project_eq ..).mp eq).resolve_right (fun k ↦ off k.1)
    exact ne (Subtype.ext (square_unique off same))
  change rest m n (move m n s x) = rest m n (move m n s y)
  rw [fixed m n s x (boundary h eq), fixed m n s y (boundary (Ne.symm h) eq.symm)]
  exact Subtype.ext eq
private def motion (m n : ℕ) := (timeQ m n).lift (moving m n) (compatible m n)
private lemma motion_at (m n : ℕ) (s : I) (x : (cell m n) ⁻¹' puncture m n) :
    motion m n (s, rest m n x) = rest m n (move m n s x) :=
  DFunLike.congr_fun ((timeQ m n).lift_comp (moving m n) (compatible m n)) (s, x)

private lemma frame_ne {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (a : axes) :
    frame hm hn a ≠ project m n center := by
  obtain ⟨b, rfl⟩ := (axesPower_quotient hm hn).surjective a
  rw [frame_project]; intro e
  exact center_off (((project_eq ..).mp e).elim (fun h ↦ h ▸ b.2) (fun h ↦ h.2.1))

public def puncturedFrame {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    C(axes, ↥({project m n center}ᶜ : Set (Space m n))) :=
  ⟨fun a ↦ ⟨frame hm hn a, frame_ne hm hn a⟩, (frame hm hn).continuous.subtype_mk _⟩

public theorem puncturedFrame_val {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (a : axes) :
    (puncturedFrame hm hn a).val = frame hm hn a := by unfold puncturedFrame; rfl

private lemma at_start (m n : ℕ) (z : puncture m n) : motion m n (0, z) = z := by
  obtain ⟨x, rfl⟩ := (restQ m n).surjective z; rw [motion_at]; apply congrArg (rest m n)
  apply Subtype.ext; apply Subtype.ext; change scale 0 x.val.val • _ = _; simp [scale]
private lemma at_end {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (z : puncture m n) :
    ∃ a : axes, puncturedFrame hm hn a = motion m n (1, z) := by
  obtain ⟨x, rfl⟩ := (restQ m n).surjective z; rw [motion_at]
  let y := (move m n 1 x).val
  have aA : square y ∈ axes := (edge y).mpr (by
    change ‖scale 1 x.val.val • _‖ = 1
    rw [norm_move 1 ((removed ..).mp x.2)]; simp)
  exact ⟨axesPower m n ⟨square y, aA⟩, Subtype.ext (frame_project hm hn ⟨_, aA⟩)⟩
private lemma fixed_frame {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (s : I) (a : axes) :
    motion m n (s, puncturedFrame hm hn a) = puncturedFrame hm hn a := by
  obtain ⟨b, rfl⟩ := (axesPower_quotient hm hn).surjective a
  obtain ⟨v, hv⟩ := onto_square b.val
  have eq : frame hm hn (axesPower m n b) = cell m n v :=
    (frame_project hm hn b).trans (congrArg (project m n) hv.symm)
  let x : (cell m n) ⁻¹' puncture m n := ⟨v, by
    change cell m n v ≠ project m n center; rw [← eq]; exact frame_ne hm hn _⟩
  have ex : puncturedFrame hm hn (axesPower m n b) = rest m n x := Subtype.ext eq
  rw [ex, motion_at, fixed m n s x ((edge v).mp (hv ▸ b.2))]

/-- **Deleting an interior point leaves the folded coordinate frame as a deformation retract.**
For positive integers $m,n$, delete the center of the square presenting the torus. Its
complement retracts onto the two quotient circles and fixes both throughout the homotopy.

Source: Derived for the quotient in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 9(d), p. 156. -/
public theorem punctured_retract {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ r : C(↥({project m n center}ᶜ : Set (Space m n)), axes),
      LeftInverse r (puncturedFrame hm hn) ∧
      Nonempty ((ContinuousMap.id _).HomotopyRel ((puncturedFrame hm hn).comp r)
        (range (puncturedFrame hm hn))) := by
  let terminal : C(puncture m n, Space m n) := ⟨fun z ↦ (motion m n (1, z)).val, by fun_prop⟩
  have mem (z : puncture m n) : readPowers m n (terminal z) ∈ axes := by
    obtain ⟨a, e⟩ := at_end hm hn z
    change readPowers m n (motion m n (1, z)).val ∈ axes; rw [← e]
    change readPowers m n (frame hm hn a) ∈ axes; rw [readPowers_frame]; exact a.2
  let r : C(puncture m n, axes) := ⟨fun z ↦ ⟨readPowers m n (terminal z), mem z⟩, by fun_prop⟩
  have left : LeftInverse r (puncturedFrame hm hn) := by
    intro a; apply Subtype.ext
    change readPowers m n (motion m n (1, puncturedFrame hm hn a)).val = _
    rw [fixed_frame]; exact readPowers_frame ..
  refine ⟨r, left, ⟨⟨⟨motion m n, at_start m n, ?_⟩, ?_⟩⟩⟩
  · intro z; obtain ⟨a, e⟩ := at_end hm hn z
    have eq : r z = a := Subtype.ext (by
      change readPowers m n (motion m n (1, z)).val = _; rw [← e]; exact readPowers_frame ..)
    change motion m n (1, z) = puncturedFrame hm hn (r z); rw [eq, e]
  · rintro t _ ⟨a, rfl⟩; exact fixed_frame hm hn t a

end AxisPowerTorus
end
