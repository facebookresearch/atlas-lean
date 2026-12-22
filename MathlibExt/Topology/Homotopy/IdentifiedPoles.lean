/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Sphere.SuspensionQuotient
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.CWComplex.Classical.Finite
import MathlibExt.Topology.Sphere.ContinuousLinearEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

/-! # The sphere with its poles identified -/

noncomputable section
open Set Function Topology Metric AlgebraicTopology
open scoped unitInterval
namespace IdentifiedPoles

/-- **The two-sphere with its poles identified.** On the metric unit two-sphere in real
three-space identify the north and south poles and make no other identifications. Give
the resulting space the quotient topology.

Source: The space in the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 7, p. 53. -/
@[expose] public def poles : Setoid (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  r x y := x = y ∨ (x = southPt 2 ∨ x = northPt 2) ∧ (y = southPt 2 ∨ y = northPt 2)
  iseqv := ⟨fun _ ↦ Or.inl rfl,
    (by rintro x y (rfl | ⟨hx,hy⟩); exacts [Or.inl rfl, Or.inr ⟨hy,hx⟩]),
    by rintro x y z (rfl | h) (rfl | k) <;> tauto⟩

@[expose] public def collapse : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Quotient poles) :=
  ⟨Quotient.mk poles, continuous_quotient_mk'⟩
public theorem collapse_eq (x y) : collapse x = collapse y ↔ x = y ∨
    (x = southPt 2 ∨ x = northPt 2) ∧ (y = southPt 2 ∨ y = northPt 2) := Quotient.eq

private def weight (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  min (dist x (southPt 2)) (dist x (northPt 2))
private lemma weight_zero (x) : weight x = 0 ↔ x = southPt 2 ∨ x = northPt 2 := by
  constructor
  · intro h; rcases min_eq_iff.mp h with h | h <;> simp_all [dist_eq_zero]
  · rintro (rfl | rfl) <;> simp [weight, dist_nonneg]
private def tag : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ × EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun x ↦ (weight x, weight x • x.val), by unfold weight; fun_prop⟩
public instance instT2 : T2Space (Quotient poles) := by
  let f := Quotient.lift tag (s := poles) (by
    rintro x y (rfl | ⟨hx,hy⟩); · rfl
    change (weight x, weight x • x.val) = (weight y, weight y • y.val)
    rw [(weight_zero _).mpr hx, (weight_zero _).mpr hy, zero_smul, zero_smul])
  apply T2Space.of_injective_continuous (f := f) _ (continuous_quot_lift _ tag.continuous)
  rintro ⟨x⟩ ⟨y⟩ eq
  have h : weight x = weight y := congrArg Prod.fst eq
  have hh : weight x • x.val = weight y • y.val := congrArg Prod.snd eq
  by_cases hz : weight x = 0
  · exact Quotient.sound (Or.inr ⟨(weight_zero _).mp hz, (weight_zero _).mp (h.symm.trans hz)⟩)
  · rw [← h] at hh; exact congrArg collapse (Subtype.ext ((smul_right_injective _ hz) hh))

@[expose] public def vertex : Quotient poles := collapse (southPt 2)
@[simp] public theorem collapse_north : collapse (northPt 2) = vertex :=
  Quotient.sound (Or.inr ⟨Or.inr rfl,Or.inl rfl⟩)

@[simp] public theorem collapse_south : collapse (southPt 2) = vertex := rfl

private def circleCoord : UnitAddCircle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).trans
    (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.unitSphereHomeomorph)

public def cylinder : C(UnitAddCircle × I, Quotient poles) :=
  collapse.comp ((sphereSuspensionQuotientMap 1).comp
    ⟨fun z ↦ (circleCoord z.1,z.2),
      (circleCoord.continuous.comp continuous_fst).prodMk continuous_snd⟩)
private lemma cyl_quot : IsQuotientMap cylinder :=
  isQuotientMap_quotient_mk'.comp ((sphereSuspensionQuotientMap_isQuotientMap 1).comp
    (circleCoord.prodCongr (Homeomorph.refl I)).isQuotientMap)
@[simp] public theorem cylinder_zero (a : UnitAddCircle) : cylinder (a,0) = vertex := by
  change collapse (sphereSuspensionQuotientMap 1 (_,0)) = _
  rw [sphereSuspensionQuotientMap_zero]; rfl
@[simp] public theorem cylinder_one (a : UnitAddCircle) : cylinder (a,1) = vertex := by
  change collapse (sphereSuspensionQuotientMap 1 (_,1)) = _
  rw [sphereSuspensionQuotientMap_one, collapse_north]
private def boundaryTime (t : I) := t = 0 ∨ t = 1
private lemma cyl_eq (a b : UnitAddCircle) (t u : I) : cylinder (a,t) = cylinder (b,u) ↔
    (a = b ∧ t = u) ∨ boundaryTime t ∧ boundaryTime u := by
  constructor
  · intro h; rcases (collapse_eq _ _).mp h with e | ⟨hx,hy⟩
    · obtain ⟨eq, he⟩ := sphereSuspensionQuotientMap_eq 1 _ _ e
      change t = u at eq; subst u
      rcases he with h0 | h1 | ab
      · exact Or.inr ⟨Or.inl h0, Or.inl h0⟩
      · exact Or.inr ⟨Or.inr h1, Or.inr h1⟩
      · exact Or.inl ⟨circleCoord.injective ab,rfl⟩
    · have ends (v : UnitAddCircle) (s : I)
          (hs : sphereSuspensionQuotientMap 1 (circleCoord v,s) = southPt 2 ∨
          sphereSuspensionQuotientMap 1 (circleCoord v,s) = northPt 2) : boundaryTime s := by
        rcases hs with l | r
        · exact Or.inl (sphereSuspensionQuotientMap_eq 1 _ (circleCoord v,0)
            (l.trans (sphereSuspensionQuotientMap_zero ..).symm)).1
        · exact Or.inr (sphereSuspensionQuotientMap_eq 1 _ (circleCoord v,1)
            (r.trans (sphereSuspensionQuotientMap_one ..).symm)).1
      exact Or.inr ⟨ends _ _ hx, ends _ _ hy⟩
  · rintro (⟨rfl,rfl⟩ | ⟨h,k⟩); · rfl
    rcases h with h | h <;> rcases k with k | k <;> subst_vars <;> simp

private def turn : C(I, UnitAddCircle) :=
  ⟨fun t ↦ (t.val : UnitAddCircle), (AddCircle.continuous_mk' _).comp continuous_subtype_val⟩
private lemma turn_one : turn 1 = 0 := by
  change ((1 : ℝ) : UnitAddCircle) = 0; exact AddCircle.coe_period _
private lemma turn_onto : Surjective turn := by
  intro y; obtain ⟨r,hr,he⟩ := (Set.ext_iff.mp (AddCircle.coe_image_Icc_eq (1 : ℝ) 0) y).mpr trivial
  exact ⟨⟨r, by simpa using hr⟩, he⟩
private lemma turn_quot : IsQuotientMap turn := .of_surjective_continuous turn_onto turn.continuous
private lemma turn_eq (s t : I) : turn s = turn t ↔ s = t ∨ boundaryTime s ∧ boundaryTime t := by
  have key (s t : I) (hs : s ≠ 1) (ht : t ≠ 1) : turn s = turn t → s = t := by
    apply fun e ↦ Subtype.ext (AddCircle.injOn_coe_Ico (1 : ℝ) 0 ?_ ?_ e)
    · exact ⟨s.2.1, by simpa using lt_of_le_of_ne s.2.2 (fun he ↦ hs (Subtype.ext he))⟩
    · exact ⟨t.2.1, by simpa using lt_of_le_of_ne t.2.2 (fun he ↦ ht (Subtype.ext he))⟩
  constructor
  · intro e; by_cases h : s = 1 <;> by_cases k : t = 1
    · exact Or.inl (h.trans k.symm)
    · subst s; have z : turn 0 = turn t := turn_one.symm.trans e
      exact Or.inr ⟨Or.inr rfl,Or.inl (key _ _ zero_ne_one k z).symm⟩
    · subst t; exact Or.inr ⟨Or.inl (key _ _ h zero_ne_one (e.trans turn_one)), Or.inr rfl⟩
    · exact Or.inl (key _ _ h k e)
  · rintro (rfl | ⟨a,b⟩); · rfl
    rcases a with a|a <;> rcases b with b|b <;> subst_vars <;>
      first | rfl | exact turn_one | exact turn_one.symm

private lemma height_ok :
    FactorsThrough (turn.comp (ContinuousMap.snd : C(UnitAddCircle × I, I))) cylinder := by
    rintro ⟨a,t⟩ ⟨b,u⟩ e; rcases (cyl_eq a b t u).mp e with ⟨_,rfl⟩ | h
    · rfl
    · exact (turn_eq t u).mpr (Or.inr h)
public def height : C(Quotient poles, UnitAddCircle) := cyl_quot.lift _ height_ok
public theorem height_cylinder (a : UnitAddCircle) (t : I) :
    height (cylinder (a,t)) = (t.val : UnitAddCircle) := by
  exact DFunLike.congr_fun (cyl_quot.lift_comp _ height_ok) (a,t)

private def arc : C(I, Quotient poles) :=
  cylinder.comp ⟨fun t ↦ (0,t), continuous_const.prodMk continuous_id⟩
private lemma arc_ok : FactorsThrough arc turn := by
  intro s t e; rcases (turn_eq s t).mp e with rfl | ⟨hs,ht⟩; · rfl
  change cylinder (0,s) = cylinder (0,t); exact (cyl_eq ..).mpr (Or.inr ⟨hs,ht⟩)
public def meridian : C(UnitAddCircle, Quotient poles) := turn_quot.lift arc arc_ok
private lemma meridian_turn (t : I) : meridian (turn t) = cylinder (0,t) := by
  exact DFunLike.congr_fun (turn_quot.lift_comp arc arc_ok) t
public theorem meridian_at (t : I) : meridian (t.val : UnitAddCircle) = cylinder (0,t) :=
  meridian_turn t
/-- **A meridian circle is a retract of the sphere with identified poles.**
The meridian from the south pole to the north pole becomes a circle after identification.
Its parameter is recovered by the circle-valued height.

Source: Derived for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 7, p. 53. -/
public theorem height_meridian : height.comp meridian = ContinuousMap.id _ := by
  ext1 a; obtain ⟨t,rfl⟩ := turn_onto a
  exact (congrArg height (meridian_turn t)).trans (height_cylinder ..)
@[simp] public theorem meridian_zero : meridian 0 = vertex := by
  exact (meridian_turn 0).trans (cylinder_zero 0)


@[expose] public def polePath (a : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Path vertex vertex where
  toFun t := collapse (sphereSuspensionQuotientMap 1 (a,t))
  continuous_toFun := collapse.continuous.comp ((sphereSuspensionQuotientMap 1).continuous.comp
    (continuous_const.prodMk continuous_id))
  source' := by simp
  target' := by simp

public theorem polePath_apply (a : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : I) :
    polePath a t = collapse (sphereSuspensionQuotientMap 1 (a,t)) := rfl

public theorem height_polePath (a : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (t : I) :
    height (polePath a t) = (t.val : UnitAddCircle) := by
  obtain ⟨u,rfl⟩ := circleCoord.surjective a; exact height_cylinder u t

private def toTime (x : ℝ) : I := projIcc 0 1 zero_le_one ((x + 1) / 2)
private lemma time_cont : Continuous toTime := by unfold toTime; fun_prop
private lemma time_val (x : ℝ) (hx : |x| ≤ 1) : (toTime x).val = (x + 1) / 2 := by
  have h := abs_le.mp hx
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one
    (by constructor <;> linarith : (x+1)/2 ∈ Icc (0 : ℝ) 1))
private def box : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ I × I where
  toFun z := (toTime (z.val 0), toTime (z.val 1))
  invFun w := ⟨![2*w.1.val-1,2*w.2.val-1], by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]; intro i
    fin_cases i <;> apply abs_le.mpr <;> dsimp <;> constructor <;>
      linarith [w.1.2.1,w.1.2.2,w.2.2.1,w.2.2.2]⟩
  left_inv z := by
    have h := (pi_norm_le_iff_of_nonneg zero_le_one).mp (mem_closedBall_zero_iff.mp z.2)
    apply Subtype.ext; funext i; fin_cases i
    · change 2 * (toTime _).val - 1 = z.val 0; rw [time_val _ (h 0)]; ring
    · change 2 * (toTime _).val - 1 = z.val 1; rw [time_val _ (h 1)]; ring
  right_inv w := by
    have ht (t : I) : toTime (2*t.val-1) = t := by
      apply Subtype.ext
      rw [time_val _ (abs_le.mpr ⟨by linarith [t.2.1],by linarith [t.2.2]⟩)]; ring
    exact Prod.ext (ht _) (ht _)
  continuous_toFun := (time_cont.comp ((continuous_apply 0).comp continuous_subtype_val)).prodMk
    (time_cont.comp ((continuous_apply 1).comp continuous_subtype_val))
  continuous_invFun := by
    apply Continuous.subtype_mk; apply continuous_pi; intro i; fin_cases i <;> dsimp <;> fun_prop

private lemma edgeTime (x : ℝ) (hx : |x| ≤ 1) : boundaryTime (toTime x) ↔ |x| = 1 := by
  have val := time_val x hx
  constructor
  · rintro (e | e) <;> apply_fun Subtype.val at e
    · apply (abs_eq zero_le_one).mpr; right; change (toTime x).val = 0 at e; linarith
    · apply (abs_eq zero_le_one).mpr; left; change (toTime x).val = 1 at e; linarith
  · intro h; rcases (abs_eq zero_le_one).mp h with h | h
    · right; apply Subtype.ext; change (toTime x).val = 1; linarith
    · left; apply Subtype.ext; change (toTime x).val = 0; linarith
private lemma norm_two (z : Fin 2 → ℝ) : ‖z‖ = max |z 0| |z 1| := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (le_max_left ..))).mpr
    intro i; fin_cases i; exacts [le_max_left .., le_max_right ..]
  · exact max_le (norm_le_pi_norm z 0) (norm_le_pi_norm z 1)
private lemma onFrame (z : closedBall (0 : Fin 2 → ℝ) 1) :
    ‖z.val‖ = 1 ↔ boundaryTime (box z).1 ∨ boundaryTime (box z).2 := by
  have h := (pi_norm_le_iff_of_nonneg zero_le_one).mp (mem_closedBall_zero_iff.mp z.2)
  change _ ↔ boundaryTime (toTime _) ∨ boundaryTime (toTime _)
  rw [norm_two, edgeTime _ (h 0), edgeTime _ (h 1)]
  constructor
  · intro eq; rcases le_total |z.val 0| |z.val 1| with a | a
    · right; exact (max_eq_right a).symm.trans eq
    · left; exact (max_eq_left a).symm.trans eq
  · rintro (e|e); exacts [le_antisymm (max_le (h 0) (h 1)) (e.ge.trans (le_max_left ..)),
      le_antisymm (max_le (h 0) (h 1)) (e.ge.trans (le_max_right ..))]

public def square : C(closedBall (0 : Fin 2 → ℝ) 1, Quotient poles) :=
  cylinder.comp ((turn.prodMap (ContinuousMap.id I)).comp (box : C(_, _)))
public theorem square_coordinates (s t : I) : ∃ z : closedBall (0 : Fin 2 → ℝ) 1,
    z.val = ![2 * s.val - 1, 2 * t.val - 1] ∧ square z = cylinder ((s.val : UnitAddCircle), t) := by
  refine ⟨box.symm (s,t),rfl,?_⟩
  change cylinder (turn (box (box.symm (s,t))).1, (box (box.symm (s,t))).2) = cylinder (turn s,t)
  rw [box.apply_symm_apply]
private lemma square_onto : Surjective square := by
  intro z; obtain ⟨⟨a,t⟩,rfl⟩ := cyl_quot.surjective z
  obtain ⟨s,rfl⟩ := turn_onto a
  use box.symm (s,t)
  change cylinder (turn (box (box.symm (s,t))).1, (box (box.symm (s,t))).2) = cylinder (turn s,t)
  rw [box.apply_symm_apply]
/-- **A single closed square presents the sphere with its poles identified.**
The horizontal coordinate runs once around the longitude circle; the vertical coordinate
runs from south to north. Both horizontal sides go to the identified point, and the two
vertical sides trace the same meridian with the same height coordinate.

Source: Constructed for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 7, p. 53. -/
public theorem square_quotient : IsQuotientMap square :=
  .of_surjective_continuous square_onto square.continuous
private lemma turn_zero_iff (s : I) : turn s = 0 ↔ boundaryTime s := by
  change turn s = turn 0 ↔ _; rw [turn_eq]; exact ⟨fun h ↦ h.elim Or.inl And.left,
    fun h ↦ Or.inr ⟨h,Or.inl rfl⟩⟩
public theorem square_boundary (z : closedBall (0 : Fin 2 → ℝ) 1) :
    square z ∈ range meridian ↔ ‖z.val‖ = 1 := by
  let s := (box z).1; let t := (box z).2
  rw [onFrame]; change cylinder (turn s,t) ∈ range meridian ↔ boundaryTime s ∨ boundaryTime t
  constructor
  · rintro ⟨a,ha⟩; obtain ⟨u,rfl⟩ := turn_onto a
    rw [meridian_turn] at ha; rcases (cyl_eq ..).mp ha with ⟨h,_⟩ | h
    · left; exact (turn_zero_iff s).mp h.symm
    · exact Or.inr h.2
  · rintro (h|h)
    · exact ⟨turn t, (meridian_turn t).trans (by rw [(turn_zero_iff s).mpr h])⟩
    · refine ⟨0, ?_⟩; rcases h with h|h <;> dsimp only [t] at * <;> rw [meridian_zero,h] <;> simp
public theorem square_interior {z w : closedBall (0 : Fin 2 → ℝ) 1} (hz : ‖z.val‖ < 1)
    (h : square z = square w) : z = w := by
  have off : ¬(boundaryTime (box z).1 ∨ boundaryTime (box z).2) := fun e ↦ hz.ne ((onFrame z).mpr e)
  rcases (cyl_eq ..).mp h with ⟨ha,ht⟩ | hb
  · rcases (turn_eq ..).mp ha with hs | hb
    · exact box.injective (Prod.ext hs ht)
    · exact (off (Or.inl hb.1)).elim
  · exact (off (Or.inr hb.1)).elim


-- A quotient which makes identifications only on the boundary has the original open ball
-- as an open cell. Use the quotient topology on the open restriction, not bijectivity alone.
private def interiorChart {d : ℕ} {Y : Type} [TopologicalSpace Y]
    (q : C(closedBall (0 : Fin d → ℝ) 1, Y)) (hq : IsQuotientMap q)
    (S : Set Y) (hs : IsClosed S) (front : ∀ z, q z ∈ S ↔ ‖z.val‖ = 1)
    (uniq : ∀ z w, ‖z.val‖ < 1 → q z = q w → z = w) :
    ball (0 : Fin d → ℝ) 1 ≃ₜ ↥(Sᶜ) := by
  have below (z : closedBall (0 : Fin d → ℝ) 1) : q z ∉ S ↔ ‖z.val‖ < 1 :=
    (front z).not.trans ⟨lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.2), LT.lt.ne⟩
  let inc : ball (0 : Fin d → ℝ) 1 ≃ₜ (q ⁻¹' Sᶜ) :=
    { toFun := fun u ↦ ⟨⟨u.val,ball_subset_closedBall u.2⟩,(below _).mpr (mem_ball_zero_iff.mp u.2)⟩
      invFun := fun z ↦ ⟨z.val.val,mem_ball_zero_iff.mpr ((below _).mp z.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let Q := Sᶜ.restrictPreimage q
  have hQ : IsQuotientMap Q := hq.restrictPreimage_isOpen hs.isOpen_compl
  let e := Equiv.ofBijective Q ⟨(fun x y h ↦ Subtype.ext (uniq _ _ ((below _).mp x.2)
    (congrArg Subtype.val h))),hQ.surjective⟩
  exact inc.trans { toEquiv := e, continuous_toFun := hQ.continuous,
                    continuous_invFun := hQ.continuous_iff.mpr (by
                      convert continuous_id using 1; funext x; exact e.symm_apply_apply x) }

private def clamp {d : ℕ} (v : Fin d → ℝ) : closedBall (0 : Fin d → ℝ) 1 :=
  ⟨fun i ↦ max (-1) (min 1 (v i)), by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]; intro i
    exact abs_le.mpr ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩⟩
private lemma clamp_cont (d : ℕ) : Continuous (clamp (d := d)) := by unfold clamp; fun_prop
private lemma clamp_fix {d : ℕ} (z : closedBall (0 : Fin d → ℝ) 1) : clamp z.val = z := by
  apply Subtype.ext; funext i; have h := abs_le.mp ((pi_norm_le_iff_of_nonneg zero_le_one).mp
    (mem_closedBall_zero_iff.mp z.2) i)
  exact (congrArg (max (-1)) (min_eq_right h.2)).trans (max_eq_right h.1)

private def cellChart {d : ℕ} {Y : Type} [TopologicalSpace Y]
    (q : C(closedBall (0 : Fin d → ℝ) 1, Y)) (S : Set Y) (e : ball (0 : Fin d → ℝ) 1 ≃ₜ S)
    (he : ∀ z : ball (0 : Fin d → ℝ) 1, q (clamp z.val) = (e z).val) :
    PartialEquiv (Fin d → ℝ) Y := by
  classical
  exact { toFun := fun z ↦ q (clamp z)
          invFun := fun y ↦ if hy : y ∈ S then (e.symm ⟨y,hy⟩).val else 0
          source := ball 0 1
          target := S
          map_source' := fun z hz ↦ (he ⟨z,hz⟩).symm ▸ (e ⟨z,hz⟩).2
          map_target' := fun y hy ↦ by simp only [dite_eq_left hy]; exact (e.symm _).2
          left_inv' := fun z hz ↦ by
            rw [he ⟨z,hz⟩, dite_eq_left (e ⟨z,hz⟩).2]
            exact congrArg Subtype.val (e.symm_apply_apply ⟨z,hz⟩)
          right_inv' := fun y hy ↦ by rw [dite_eq_left hy, he, e.apply_symm_apply] }

private lemma cellChart_inv {d : ℕ} {Y : Type} [TopologicalSpace Y]
    (q : C(closedBall (0 : Fin d → ℝ) 1, Y)) (S : Set Y) (e : ball (0 : Fin d → ℝ) 1 ≃ₜ S) (he) :
    ContinuousOn (cellChart q S e he).symm S := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_subtype_val.comp e.symm.continuous).congr (fun y ↦ by simp [cellChart,y.2])

private def lineBox : closedBall (0 : Fin 1 → ℝ) 1 ≃ₜ I where
  toFun z := toTime (z.val 0)
  invFun t := ⟨fun _ ↦ 2*t.val-1, by rw [mem_closedBall_zero_iff, pi_norm_const];
                                      exact abs_le.mpr ⟨by linarith [t.2.1],by linarith [t.2.2]⟩⟩
  left_inv z := by
    apply Subtype.ext; funext i; have ei : i = 0 := Subsingleton.elim ..; subst i
    change 2 * (toTime _).val - 1 = z.val 0
    rw [time_val _ ((pi_norm_le_iff_of_nonneg zero_le_one).mp (mem_closedBall_zero_iff.mp z.2) 0)]
    ring
  right_inv t := by
    apply Subtype.ext; change (toTime _).val = t.val
    rw [time_val _ (abs_le.mpr ⟨by linarith [t.2.1],by linarith [t.2.2]⟩)]; ring
  continuous_toFun := time_cont.comp ((continuous_apply 0).comp continuous_subtype_val)
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop
private def loopDisk := turn.comp (ContinuousMap.ofClass lineBox)
private lemma line_norm (z : Fin 1 → ℝ) : ‖z‖ = |z 0| := by
  have h : z = fun _ ↦ z 0 := funext fun i ↦ congrArg z (Subsingleton.elim i 0)
  exact (congrArg norm h).trans (pi_norm_const _)
private lemma loop_front (z) : loopDisk z ∈ ({0} : Set UnitAddCircle) ↔ ‖z.val‖ = 1 := by
  change turn (toTime (z.val 0)) = 0 ↔ _
  rw [turn_zero_iff, edgeTime _ ((pi_norm_le_iff_of_nonneg zero_le_one).mp
    (mem_closedBall_zero_iff.mp z.2) 0), line_norm]
private def openLine := interiorChart loopDisk (turn_quot.comp lineBox.isQuotientMap) {0}
  isClosed_singleton loop_front (by
    intro z w hz h; rcases (turn_eq ..).mp h with e | hb; · exact lineBox.injective e
    exact (hz.ne ((loop_front z).mp ((turn_zero_iff _).mpr hb.1))).elim)
private def chartTwo := interiorChart square square_quotient (range meridian)
  (isCompact_range meridian.continuous).isClosed square_boundary (fun _ _ ↦ square_interior)
private def lineTarget := meridian '' ({0}ᶜ : Set UnitAddCircle)
private lemma meri_emb : IsEmbedding meridian :=
  .of_leftInverse
    (show LeftInverse height meridian from fun a ↦ DFunLike.congr_fun height_meridian a)
    height.continuous meridian.continuous
private def openMeridian : ball (0 : Fin 1 → ℝ) 1 ≃ₜ lineTarget :=
  openLine.trans (meri_emb.homeomorphImage _)
public theorem open_face : Nonempty (ball (0 : Fin 2 → ℝ) 1 ≃ₜ ↥((range meridian)ᶜ)) :=
  ⟨chartTwo⟩

private def faceChart := cellChart square (range meridian)ᶜ chartTwo (fun z ↦ by
  rw [show clamp z.val = ⟨z.val,ball_subset_closedBall z.2⟩ from
    clamp_fix ⟨z.val,ball_subset_closedBall z.2⟩]; rfl)
private def lineChart := cellChart (meridian.comp loopDisk) lineTarget openMeridian (fun z ↦ by
  rw [show clamp z.val = ⟨z.val,ball_subset_closedBall z.2⟩ from
    clamp_fix ⟨z.val,ball_subset_closedBall z.2⟩]; rfl)


private def pointChart : PartialEquiv (Fin 0 → ℝ) (Quotient poles) where
  toFun := fun _ ↦ vertex
  invFun := fun _ ↦ 0
  source := ball 0 1
  target := {vertex}
  map_source' _ _ := rfl
  map_target' _ _ := mem_ball_self zero_lt_one
  left_inv' _ _ := Subsingleton.elim ..
  right_inv' _ h := h.symm

private def Cells : ℕ → Type
  | 0 | 1 | 2 => Unit
  | _ + 3 => Empty
private def charts : (n : ℕ) → Cells n → PartialEquiv (Fin n → ℝ) (Quotient poles)
  | 0, _ => pointChart
  | 1, _ => lineChart
  | 2, _ => faceChart
  | _ + 3, a => nomatch a

private lemma closeTwo : faceChart '' closedBall 0 1 = univ := by
  ext y; simp only [mem_univ, iff_true]; obtain ⟨z,rfl⟩ := square_onto y
  exact ⟨z.val,z.2,congrArg square (clamp_fix z)⟩
private lemma closeOne : lineChart '' closedBall 0 1 = range meridian := by
  ext y; constructor
  · rintro ⟨z,_,rfl⟩; exact mem_range_self _
  · rintro ⟨a,rfl⟩; obtain ⟨t,rfl⟩ := turn_onto a; let z := lineBox.symm t
    refine ⟨z.val,z.2,?_⟩
    change meridian (turn (lineBox (clamp z.val))) = meridian (turn t)
    rw [clamp_fix, lineBox.apply_symm_apply]
private lemma closeZero : pointChart '' closedBall 0 1 = {vertex} := by
  ext y; constructor
  · rintro ⟨_,_,rfl⟩; rfl
  · rintro rfl; exact ⟨0,mem_closedBall_self zero_le_one,rfl⟩
private def indexAt (y : Quotient poles) : ℕ := by
  classical exact if y = vertex then 0 else if y ∈ range meridian then 1 else 2
private lemma cell_index : ∀ d (j : Cells d) z, z ∈ ball (0 : Fin d → ℝ) 1 →
    indexAt (charts d j z) = d
  | 0, _, _, _ => by simp [indexAt, charts, pointChart]
  | 1, _, z, hz => by
    have h := lineChart.map_source hz
    obtain ⟨a,ha,eq⟩ := (show lineChart z ∈ lineTarget from h)
    have hne : meridian a ≠ vertex := fun he ↦ ha (meri_emb.injective (he.trans meridian_zero.symm))
    change indexAt (lineChart z) = 1; rw [← eq]; simp [indexAt,hne]
  | 2, _, z, hz => by
    have h : faceChart z ∉ range meridian := faceChart.map_source hz
    have hn : faceChart z ≠ vertex := fun eq ↦ h ⟨0, meridian_zero.trans eq.symm⟩
    change indexAt (faceChart z) = 2; simp [indexAt,h,hn]
  | _ + 3, j, _, _ => nomatch j
private lemma fin_cells : ∀ n, Finite (Cells n)
  | 0 | 1 | 2 | _ + 3 => by dsimp [Cells]; infer_instance
private lemma cell_sub : ∀ n, Subsingleton (Cells n)
  | 0 | 1 | 2 | _ + 3 => by dsimp [Cells]; infer_instance
private lemma attaches : ∀ n (j : Cells n), MapsTo (charts n j) (sphere 0 1)
    (⋃ (m < n) (i : Cells m), charts m i '' closedBall 0 1)
  | 0, _, z, hz => by simp [sphere_eq_empty_of_subsingleton] at hz
  | 1, _, z, hz => by
    refine mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by decide,mem_iUnion.mpr ⟨(),?_⟩⟩⟩
    change lineChart z ∈ pointChart '' _; rw [closeZero]
    change meridian (loopDisk (clamp z)) = vertex
    have e := mem_sphere_zero_iff_norm.mp hz
    have h : ‖(clamp z).val‖ = 1 := by rw [show clamp z = ⟨z,mem_closedBall_zero_iff.mpr e.le⟩
      from clamp_fix ⟨z,mem_closedBall_zero_iff.mpr e.le⟩]; exact e
    rw [show loopDisk (clamp z) = 0 from (loop_front _).mpr h, meridian_zero]
  | 2, _, z, hz => by
    refine mem_iUnion.mpr ⟨1,mem_iUnion.mpr ⟨by decide,mem_iUnion.mpr ⟨(),?_⟩⟩⟩
    change faceChart z ∈ lineChart '' _; rw [closeOne]; change square (clamp z) ∈ range meridian
    rw [square_boundary]; have e := mem_sphere_zero_iff_norm.mp hz
    rw [show clamp z = ⟨z,mem_closedBall_zero_iff.mpr e.le⟩ from
      clamp_fix ⟨z,mem_closedBall_zero_iff.mpr e.le⟩]; exact e
  | _ + 3, a, _, _ => nomatch a

@[instance_reducible] private def cw : CWComplex (univ : Set (Quotient poles)) :=
  CWComplex.mkFiniteType _ Cells charts fin_cells (by
      rintro (_|_|_|n) a <;> first | rfl | exact nomatch a)
    (by rintro (_|_|_|n) a
        · exact continuous_const.continuousOn
        · exact (meridian.continuous.comp (loopDisk.continuous.comp (clamp_cont 1))).continuousOn
        · exact (square.continuous.comp (clamp_cont 2)).continuousOn
        · exact nomatch a)
    (by rintro (_|_|_|n) a
        · exact continuous_const.continuousOn
        · apply cellChart_inv (meridian.comp loopDisk) lineTarget openMeridian
          intro z; rw [show clamp z.val = ⟨z.val,ball_subset_closedBall z.2⟩ from
            clamp_fix ⟨z.val,ball_subset_closedBall z.2⟩]; rfl
        · apply cellChart_inv square _ chartTwo
          intro z; rw [show clamp z.val = ⟨z.val,ball_subset_closedBall z.2⟩ from
            clamp_fix ⟨z.val,ball_subset_closedBall z.2⟩]; rfl
        · exact nomatch a)
    (by rintro ⟨i,a⟩ _ ⟨j,b⟩ _ ne; apply disjoint_left.mpr
        rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,eq⟩; have ij := (cell_index i a z hz).symm.trans
          ((congrArg indexAt eq.symm).trans (cell_index j b w hw)); subst j
        exact ne (congrArg (Sigma.mk i) ((cell_sub i).elim a b))) attaches
    (by intro A _ h; have H := h 2 (); change IsClosed (A ∩ faceChart '' _) at H
        simpa only [closeTwo,inter_univ] using H)
    (by apply eq_univ_of_forall; intro y
        refine mem_iUnion.mpr ⟨2,mem_iUnion.mpr ⟨(),?_⟩⟩
        change y ∈ faceChart '' _; rw [closeTwo]; trivial)

/-- **The sphere with its poles identified has one cell in each dimension zero to two.**
The vertex is the pole class. The closed one-cell is the projected meridian; the
characteristic square of the unique two-cell covers the whole space. There are no cells
in dimensions three and above.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 7, p. 53. -/
public theorem cell_structure : ∃ K : CWComplex (univ : Set (Quotient poles)), letI := K
    Nonempty (Unique (Topology.CWComplex.cell (univ : Set (Quotient poles)) 0)) ∧
    Nonempty (Unique (Topology.CWComplex.cell (univ : Set (Quotient poles)) 1)) ∧
    Nonempty (Unique (Topology.CWComplex.cell (univ : Set (Quotient poles)) 2)) ∧
    (∀ n, IsEmpty (Topology.CWComplex.cell (univ : Set (Quotient poles)) (n+3))) ∧
    (∀ j, CWComplex.closedCell (C := (univ : Set (Quotient poles))) 0 j = {vertex}) ∧
    (∀ j, CWComplex.closedCell (C := (univ : Set (Quotient poles))) 1 j = range meridian) ∧
    (∀ j, CWComplex.closedCell (C := (univ : Set (Quotient poles))) 2 j = univ) ∧
    ∀ j (z : closedBall (0 : Fin 2 → ℝ) 1),
      Topology.CWComplex.map (C := (univ : Set (Quotient poles))) 2 j z.val = square z := by
  refine ⟨cw, ⟨inferInstanceAs (Unique Unit)⟩, ⟨inferInstanceAs (Unique Unit)⟩,
    ⟨inferInstanceAs (Unique Unit)⟩, fun _ ↦ inferInstanceAs (IsEmpty Empty),
    fun _ ↦ closeZero, fun _ ↦ closeOne, fun _ ↦ closeTwo, fun _ z ↦ congrArg square (clamp_fix z)⟩

end IdentifiedPoles
end
