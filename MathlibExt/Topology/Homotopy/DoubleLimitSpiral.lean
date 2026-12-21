/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # The planar double-limit spiral and its translation flow -/
noncomputable section
open Set Metric Filter Topology Function
open scoped unitInterval

namespace LimitSpiral

/-- **The spiral with two circular limits.**
At real parameter $u$ the planar spiral has radius $2+\tanh u$ and angle $u$ in radians.

Source: F. Paulin, [*Topologie algébrique élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=178), ENS 2009–10,
E.85(3), p. 178, and [solution, p. 193](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=193), poses this parametrised space. It
follows the example after Theorem 2C.3 in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition (not read; unverified), §2.C; the results are derived here. -/
public def spiral (u : ℝ) : ℂ := (2 + Real.tanh u) • (Circle.exp u : ℂ)

/-- **The double-limit spiral space in the complex plane.**
Take the union of the radius-one circle, the spiral of radius $2+\tanh u$ at angle $u$,
and the radius-three circle, with the topology induced from the complex plane.

Source: F. Paulin, [*Topologie algébrique élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=178), ENS 2009–10,
E.85(3), p. 178, and [solution, p. 193](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=193), poses this space. It follows the
example after Theorem 2C.3 in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition (not read; unverified), §2.C; the results are derived here. -/
@[expose]
public def locus : Set ℂ := {z | ‖z‖ = 1 ∨ z ∈ range spiral ∨ ‖z‖ = 3}

private lemma ctanh : Continuous Real.tanh := by
  simp_rw [show Real.tanh
    = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'

public theorem spiral_apply (u : ℝ) : spiral u = (2 + Real.tanh u) • (Circle.exp u : ℂ) := by rfl

public theorem continuous_spiral : Continuous spiral :=
  (continuous_const.add ctanh).smul (continuous_subtype_val.comp Circle.exp.continuous)

public theorem radius (u : ℝ) : ‖spiral u‖ = 2 + Real.tanh u := by
  unfold spiral; rw [norm_smul, Real.norm_eq_abs, Circle.norm_coe, mul_one, abs_of_nonneg]
  linarith [Real.neg_one_lt_tanh u]

public theorem bounds (z : locus) : 1 ≤ ‖z.val‖ ∧ ‖z.val‖ ≤ 3 := by
  rcases z.property with h | ⟨t, h⟩ | h
  · rw [h]; norm_num
  · rw [← h, radius]; constructor <;> linarith [Real.neg_one_lt_tanh t, Real.tanh_lt_one t]
  · rw [h]; norm_num

private lemma continuousAt_parameter {z : ℂ} (h : ‖z‖ ∈ Ioo 1 3) : ContinuousAt
    (fun w : ℂ ↦ Real.artanh (‖w‖ - 2)) z := by
  let f := fun w : ℂ ↦ ‖w‖ - 2
  have c : Continuous f := continuous_norm.sub continuous_const
  have s : 0 < (1 + f z) / (1 - f z) := by apply div_pos <;> dsimp [f] <;> linarith [h.1, h.2]
  have d : ContinuousAt (fun w ↦ (1 + f w) / (1 - f w)) z :=
    (continuous_const.add c).continuousAt.div ((continuous_const.sub c).continuousAt)
      (by dsimp [f]; linarith [h.2])
  exact d.sqrt.log (Real.sqrt_pos.mpr s).ne'

private lemma param (u : ℝ) : Real.artanh (‖spiral u‖ - 2) = u := by
  rw [radius]; simpa only [add_sub_cancel_left] using Real.artanh_tanh u

private lemma closed_locus : IsClosed locus := by
  apply isClosed_of_closure_subset; intro z hz
  have band : locus ⊆ {w : ℂ | ‖w‖ ∈ Icc 1 3} := fun w hw ↦ bounds ⟨w, hw⟩
  have h := closure_minimal band (isClosed_Icc.preimage continuous_norm) hz
  by_cases h1 : ‖z‖ = 1; · exact Or.inl h1
  by_cases h3 : ‖z‖ = 3; · exact Or.inr (Or.inr h3)
  have hi : ‖z‖ ∈ Ioo 1 3 := ⟨lt_of_le_of_ne h.1 (Ne.symm h1), lt_of_le_of_ne h.2 h3⟩
  have U := (isOpen_Ioo.preimage continuous_norm).mem_nhds hi
  have freq := (mem_closure_iff_frequently.mp hz).and_eventually U
  have eq : ∃ᶠ w in 𝓝 z, spiral (Real.artanh (‖w‖ - 2)) = w := by
    apply freq.mono; rintro w ⟨hw, hu⟩; rcases hw with e | ⟨t, rfl⟩ | e
    · exact (hu.1.ne e.symm).elim
    · rw [param]
    · exact (hu.2.ne e).elim
  exact Or.inr (Or.inl ⟨_, tendsto_nhds_unique_of_frequently_eq
    ((continuous_spiral.continuousAt.comp (continuousAt_parameter hi))) continuousAt_id eq⟩)

/-- **The two circles together with the intervening planar spiral form a compact set.**
The spiral space, with its planar subspace topology, is compact.

Source: Follows A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition (not read; unverified),
§2.C, example after Theorem 2C.3; the results are derived here. -/
public theorem compact : IsCompact locus :=
  (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset closed_locus
  (fun z hz ↦ mem_closedBall_zero_iff.mpr (bounds ⟨z, hz⟩).2)

private lemma nonzero (z : locus) : z.val ∈ ({0}ᶜ : Set ℂ) := by
  intro h; have eq : z.val = 0 := h; have lo := (bounds z).1; rw [eq, norm_zero] at lo; linarith

private def away : C(locus, ({0}ᶜ : Set ℂ)) :=
  ⟨fun z ↦ ⟨z.val, nonzero z⟩, continuous_subtype_val.subtype_mk nonzero⟩

/-- The unit direction $z/\lVert z\rVert$ of a point $z$ of the spiral space, as a point of the
circle. -/
public def direction (z : locus) : Circle := (homeomorphUnitSphereProd ℂ (away z)).1

private lemma dir_val (z : locus) : (direction z : ℂ) = ‖z.val‖⁻¹ • z.val := by
  change (1 : ℝ) • (‖z.val‖⁻¹ • z.val) = _; exact one_smul _ _

public theorem continuous_direction : Continuous direction :=
  ((homeomorphUnitSphereProd ℂ).continuous.comp away.continuous).fst

private lemma recover (z : locus) : ‖z.val‖ • (direction z : ℂ) = z.val := by
  rw [dir_val]; rw [smul_smul, mul_inv_cancel₀ (by linarith [(bounds z).1]), one_smul]

/-- The spiral as a map from $\mathbb R$ into the spiral space. -/
public def thread (u : ℝ) : locus := ⟨spiral u, Or.inr (Or.inl ⟨u, rfl⟩)⟩

public theorem thread_val (u : ℝ) : (thread u).val = spiral u := by rfl

public theorem continuous_thread : Continuous thread := continuous_spiral.subtype_mk _

public theorem direction_thread (u : ℝ) : direction (thread u) = Circle.exp u := by
  apply Circle.coe_injective; rw [dir_val]; change ‖spiral u‖⁻¹ • ((2 + Real.tanh u) • _) = _
  rw [radius, smul_smul, inv_mul_cancel₀ (by linarith [Real.neg_one_lt_tanh u]), one_smul]

public theorem thread_homeo : ∃ e : ℝ ≃ₜ (range thread), ∀ u, (e u).val = thread u := by
  let g : ℂ → ℝ := fun w ↦ Real.artanh (‖w‖ - 2)
  refine ⟨{toFun := fun u ↦ ⟨thread u, mem_range_self u⟩, invFun := fun z ↦ g z.val.val,
           left_inv :=
             param, right_inv :=
             ?_, continuous_toFun := (continuous_spiral.subtype_mk _).subtype_mk _,
           continuous_invFun := ?_}, fun _ ↦ rfl⟩
  · rintro ⟨_, u, rfl⟩; exact Subtype.ext (congrArg thread (param u))
  · apply continuous_iff_continuousAt.mpr; intro z
    have hi : ‖z.val.val‖ ∈ Ioo 1 3 := by
      obtain ⟨u, hu⟩ := z.2; rw [← hu]; change ‖spiral u‖ ∈ Ioo 1 3
      rw [radius]; constructor <;> linarith [Real.tanh_lt_one u, Real.neg_one_lt_tanh u]
    have c : Continuous fun w : range thread ↦ w.val.val :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ContinuousAt.comp (f := fun w : range thread ↦ w.val.val) (continuousAt_parameter hi)
      (c.continuousAt (x := z))

/-- **The two marked limit circles of the planar spiral.**
The inner parametrization is the unit circle itself; the outer one multiplies each unit
direction by three. The outer-circle flag distinguishes the two parametrizations.

Source: Follows A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition (not read; unverified),
§2.C, example after Theorem 2C.3; the results are derived here. -/
public def rim (outer : Bool) (c : Circle) : locus := if outer then
  ⟨(3 : ℝ) • (c : ℂ), Or.inr (Or.inr (by simp))⟩ else ⟨c, Or.inl c.norm_coe⟩

public theorem rim_val (b : Bool) (c : Circle) : (rim b c).val =
    (if b then (3 : ℝ) else 1) • (c : ℂ) := by cases b <;> simp [rim]

public theorem continuous_rim (b : Bool) : Continuous (rim b) := by
  cases b <;> unfold rim <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact continuous_subtype_val.subtype_mk _
  · exact ((continuous_const (y :=
    (3 : ℝ))).smul (continuous_subtype_val : Continuous fun c : Circle ↦ (c : ℂ))).subtype_mk _

public theorem rim_norm (b : Bool) (c : Circle) : ‖(rim b c).val‖ = if b then 3 else 1 := by
  rw [rim_val]; cases b <;> simp

public theorem direction_rim (b : Bool) (c : Circle) : direction (rim b c) = c := by
  apply Circle.coe_injective; rw [dir_val]
  rw [rim_norm, rim_val, smul_smul]; cases b <;> norm_num

public theorem cases_point (z : locus) : (∃ u, thread u = z) ∨ ∃ b c, rim b c = z := by
  rcases z.property with h | ⟨u, hu⟩|h
  · right; refine ⟨false, direction z, Subtype.ext ?_⟩
    exact (rim_val ..).trans (h ▸ recover z)
  · exact Or.inl ⟨u, Subtype.ext hu⟩
  · right; refine ⟨true, direction z, Subtype.ext ?_⟩
    exact (rim_val ..).trans (h ▸ recover z)

private def den (t r : ℝ) := Real.cosh t + (r - 2) * Real.sinh t

private def next (t r : ℝ) := 2 + (Real.sinh t + (r - 2) * Real.cosh t) / den t r

private lemma denpos (t r : ℝ) (hr : r ∈ Icc 1 3) : 0 < den t r := by
  have ha : |r - 2| ≤ 1 := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have h : |Real.sinh t| < Real.cosh t := abs_lt.mpr ⟨by
    have h := Real.sinh_lt_cosh (x := -t); rw [Real.sinh_neg, Real.cosh_neg] at h; linarith,
    Real.sinh_lt_cosh t⟩
  have k := mul_le_mul_of_nonneg_right ha (abs_nonneg (Real.sinh t))
  rw [← abs_mul, one_mul] at k; unfold den; linarith [(abs_le.mp k).1]

private lemma next_spiral (u t : ℝ) : next t (2 + Real.tanh u) = 2 + Real.tanh (u + t) := by
  unfold next den; rw [add_sub_cancel_left, Real.tanh_eq_sinh_div_cosh,
    Real.tanh_eq_sinh_div_cosh, Real.sinh_add, Real.cosh_add]
  congr 1; field_simp [ne_of_gt (Real.cosh_pos u), ne_of_gt (Real.cosh_pos (u + t))]; ring

private lemma next_rim (b : Bool) (t : ℝ) : next t (if b then 3 else 1) = if b then 3 else 1 := by
  cases b
  · change next t 1 = 1; have d := denpos t 1 (by norm_num); unfold next; change 2 + _ / den t 1 = 1
    apply (eq_sub_iff_add_eq').mp; apply (div_eq_iff d.ne').mpr; unfold den; ring
  · change next t 3 = 3; have d := denpos t 3 (by norm_num); unfold next; change 2 + _ / den t 3 = 3
    apply (eq_sub_iff_add_eq').mp; apply (div_eq_iff d.ne').mpr; unfold den; ring

private def moved (t : ℝ) (z : locus) :=
  next t ‖z.val‖ • ((Circle.exp t * direction z : Circle) : ℂ)

private lemma on_spiral (t u : ℝ) : moved t (thread u) = (thread (u + t)).val := by
  unfold moved; rw [direction_thread, mul_comm, ← Circle.exp_add]
  change next t ‖spiral u‖ • _ = spiral (u + t)
  rw [radius, next_spiral]; rfl

private lemma on_rim (t : ℝ) (b : Bool) (c : Circle) : moved t (rim b c) = (rim b
    (Circle.exp t * c)).val := by
  rw [moved, rim_norm, next_rim, direction_rim, rim_val]

private lemma cont_moved : Continuous fun p : ℝ × locus ↦ moved p.1 p.2 := by
  have ht : Continuous (fun p : ℝ × locus ↦ Real.sinh p.1) :=
    Real.continuous_sinh.comp continuous_fst
  have hc : Continuous (fun p : ℝ × locus ↦ Real.cosh p.1) :=
    Real.continuous_cosh.comp continuous_fst
  have hr : Continuous (fun p : ℝ × locus ↦ ‖p.2.val‖ - 2) :=
    (continuous_subtype_val.comp continuous_snd).norm.sub continuous_const
  have hn : Continuous (fun p : ℝ × locus ↦ next p.1 ‖p.2.val‖) :=
    continuous_const.add ((ht.add (hr.mul hc)).div (hc.add (hr.mul ht)) (fun p ↦ (denpos p.1 _
    (bounds p.2)).ne'))
  exact hn.smul (continuous_subtype_val.comp ((Circle.exp.continuous.comp continuous_fst).mul
    (continuous_direction.comp continuous_snd)))

private def motion (t : ℝ) (z : locus) : locus := ⟨moved t z, by
  rcases cases_point z with ⟨u, rfl⟩ | ⟨b, c, rfl⟩
  · rw [on_spiral]; exact (thread _).property
  · rw [on_rim]; exact (rim ..).property⟩

private lemma continuous_motion : Continuous fun p : ℝ × locus ↦ motion p.1 p.2 :=
  cont_moved.subtype_mk _

private lemma inv (t : ℝ) (z : locus) : motion (-t) (motion t z) = z := by
  rcases cases_point z with ⟨u, rfl⟩ | ⟨b, c, rfl⟩
  · rw [show motion t (thread u) = thread (u + t) from Subtype.ext (on_spiral ..),
        show motion (-t) (thread (u + t)) = thread ((u + t) + -t) from Subtype.ext (on_spiral ..)]
    simp
  · rw [show motion t (rim b c) = rim b (Circle.exp t * c) from Subtype.ext (on_rim ..),
        show motion (-t) (rim b _) = rim b (Circle.exp (-t) * (Circle.exp t * c)) from Subtype.ext
          (on_rim ..)]; simp

/-- **Translation along the spiral extends to rotation on both limit circles.**
For each real time $t$, translation of the spiral parameter by $t$ and rotation of each
limit circle by $t$ radians form a self-homeomorphism of the planar subspace.

Source: Follows the time-one map in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition (not read; unverified), §2.C;
the results, including the full real-time family for this parametrization, are derived here. -/
public def shift (t : ℝ) : locus ≃ₜ locus where
  toFun := motion t
  invFun := motion (-t)
  left_inv := inv t
  right_inv := fun z ↦ by simpa only [neg_neg] using inv (-t) z
  continuous_toFun := continuous_motion.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_motion.comp (continuous_const.prodMk continuous_id)

public theorem shift_thread (t u : ℝ) : shift t (thread u) = thread (u + t) :=
  Subtype.ext (on_spiral ..)

public theorem shift_rim (t : ℝ) (b : Bool) (c : Circle) : shift t (rim b c) = rim b
    (Circle.exp t * c) :=
  Subtype.ext (on_rim ..)

public theorem shift_continuous : Continuous fun p : ℝ × locus ↦ shift p.1 p.2 := continuous_motion

public theorem shift_homotopic (t : ℝ) : (ContinuousMap.id locus).Homotopic
    (shift t : C(locus, locus)) := by
  let k : C(I × locus, ℝ × locus) := ⟨fun p ↦ ((p.1 : ℝ) * t, p.2), by fun_prop⟩
  let F : C(ℝ × locus, locus) := ⟨_, shift_continuous⟩
  refine ⟨{ toContinuousMap := F.comp k
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro z; change shift (0 * t) z = z; rw [zero_mul]
    rcases cases_point z with ⟨u, rfl⟩ | ⟨b, c, rfl⟩ <;> simp [shift_thread, shift_rim]
  · intro z; change shift (1 * t) z = _; rw [one_mul]; rfl

public theorem no_fixed (z : locus) : shift 1 z ≠ z := by
  rcases cases_point z with ⟨u, rfl⟩ | ⟨b, c, rfl⟩
  · intro he; rw [shift_thread] at he
    have eq := congrArg (fun z : locus ↦ Real.artanh (‖z.val‖ - 2)) he
    change Real.artanh (‖spiral (u + 1)‖ - 2) = Real.artanh (‖spiral u‖ - 2) at eq
    rw [param, param] at eq; linarith
  · intro he; rw [shift_rim] at he; have eq := congrArg direction he
    rw [direction_rim, direction_rim] at eq
    have e1 : Circle.exp 1 = 1 := mul_right_cancel (eq.trans (one_mul c).symm)
    have arg := Circle.arg_exp (x := 1) (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])
    rw [e1] at arg; simp at arg

end LimitSpiral
end
