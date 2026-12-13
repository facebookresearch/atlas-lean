/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Homeomorph.Quotient
public import Mathlib.Tactic

/-! # Coordinates adapted to two marks on the boundary of a disk -/
public noncomputable section
open Set Function Topology Metric
namespace PinchedDisk
abbrev Disk :=
  closedBall (0 : ℂ) 1

@[expose]
def onRim (p : Disk) :=
  ‖p.val‖ = 1

@[expose]
def rimPoint (z : Circle) : Disk :=
  ⟨z.val, by rw [mem_closedBall, dist_zero_right, Circle.norm_coe]⟩

@[expose]
def left : Disk :=
  ⟨-1, by simp⟩

@[expose]
def right : Disk :=
  ⟨1, by simp⟩

private lemma squares (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma bound (p : Disk) : p.val.re ^ 2 + p.val.im ^ 2 ≤ 1 := by
  rw [squares]
  have h : ‖p.val‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using p.property
  nlinarith [sq_nonneg (1 - ‖p.val‖),
    mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 + ‖p.val‖ by positivity)]

lemma memDisk {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) : (⟨x, y⟩ : ℂ) ∈ closedBall 0 1 := by
  rw [mem_closedBall, dist_zero_right]; have e := squares (⟨x, y⟩ : ℂ)
  change x ^ 2 + y ^ 2 = _ at e; nlinarith [norm_nonneg (⟨x, y⟩ : ℂ)]

private lemma imBound (p : Disk) : -1 ≤ p.val.im ∧ p.val.im ≤ 1 := by
  have h := bound p
  constructor <;>
    nlinarith [sq_nonneg p.val.re, sq_nonneg (p.val.im + 1), sq_nonneg (p.val.im - 1)]

private lemma denPos {c : ℝ} (hc : |c| < 1) (p : Disk) : 0 < 1 + c * p.val.im := by
  have h := imBound p
  have t : |c * p.val.im| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr h)) hc
  exact by linarith [(abs_lt.mp t).1]

private def boost {l c : ℝ} (h : l ^ 2 + c ^ 2 = 1) (hc : |c| < 1) (p : Disk) : Disk := by
  refine
    ⟨⟨l * p.val.re / (1 + c * p.val.im), (p.val.im + c) / (1 + c * p.val.im)⟩,
      memDisk ?_⟩
  rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos (denPos hc p))]
  have e := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg l) (sub_nonpos.mpr (bound p))
  nlinarith only [e,
    show
      (l * p.val.re) ^ 2 + (p.val.im + c) ^ 2 - (1 + c * p.val.im) ^ 2 =
        l ^ 2 * (p.val.re ^ 2 + p.val.im ^ 2 - 1)
      from by linear_combination (1 - p.val.im ^ 2) * h]

private lemma boostC {l c : ℝ} (h : l ^ 2 + c ^ 2 = 1) (hc : |c| < 1) :
    Continuous (boost h hc) := by
  have x :=
    Complex.continuous_re.comp
      (continuous_subtype_val (p := fun z : ℂ ↦ z ∈ closedBall 0 1))
  have y :=
    Complex.continuous_im.comp
      (continuous_subtype_val (p := fun z : ℂ ↦ z ∈ closedBall 0 1))
  have d : Continuous (fun p : Disk ↦ 1 + c * p.val.im) :=
    continuous_const.add (continuous_const.mul y)
  apply Continuous.subtype_mk
  exact
    Complex.equivRealProdCLM.symm.continuous.comp
      (((continuous_const.mul x).div d (fun z ↦ (denPos hc z).ne')).prodMk
        ((y.add continuous_const).div d (fun z ↦ (denPos hc z).ne')))

private lemma undo {l c : ℝ} (h : l ^ 2 + c ^ 2 = 1) (hc : |c| < 1) (hl : l ≠ 0)
    (p : Disk) :
    boost (l := l) (c := -c) (by nlinarith) (by simpa using hc) (boost h hc p) = p := by
  let d := 1 + c * p.val.im; have hd : d ≠ 0 := (denPos hc p).ne'
  have f : 1 + (-c) * ((p.val.im + c) / d) = l ^ 2 / d := by
    field_simp [hd]; dsimp [d]
    linear_combination -h
  apply Subtype.ext; apply Complex.ext
  · change l * (l * p.val.re / d) / (1 + -c * ((p.val.im + c) / d)) = p.val.re; rw [f]
    field_simp
  · change ((p.val.im + c) / d + -c) / (1 + -c * ((p.val.im + c) / d)) = p.val.im
    rw [f]; field_simp; dsimp [d]; linear_combination -p.val.im * h

private def bend {l c : ℝ} (h : l ^ 2 + c ^ 2 = 1) (hc : |c| < 1) (hl : l ≠ 0) :
    Disk ≃ₜ Disk where
  toFun := boost h hc
  invFun := boost (l := l) (c := -c) (by nlinarith) (by simpa using hc)
  left_inv := undo h hc hl
  right_inv
    p := by
    simpa only [neg_neg] using
      (undo (l := l) (c := -c) (by nlinarith) (by simpa using hc) hl p)
  continuous_toFun := boostC ..
  continuous_invFun := boostC ..

private def rotate (r : Circle) : Disk ≃ₜ Disk where
  toFun
    p :=
    ⟨r.val * p.val, by
      change dist _ 0 ≤ 1
      rw [dist_zero_right, norm_mul, Circle.norm_coe, one_mul]
      simpa only [mem_closedBall, dist_zero_right] using p.property⟩
  invFun
    p :=
    ⟨r⁻¹.val * p.val, by
      change dist _ 0 ≤ 1
      rw [dist_zero_right, norm_mul, Circle.norm_coe, one_mul]
      simpa only [mem_closedBall, dist_zero_right] using p.property⟩
  left_inv
    p :=
    Subtype.ext
      (by
        change ((r⁻¹ : Circle) : ℂ) * (r.val * p.val) = _
        rw [← mul_assoc, ← Circle.coe_mul]; simp)
  right_inv
    p :=
    Subtype.ext
      (by
        change r.val * (((r⁻¹ : Circle) : ℂ) * p.val) = _
        rw [← mul_assoc, ← Circle.coe_mul]; simp)
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _

private lemma rotate_rim (r : Circle) (p : Disk) : onRim (rotate r p) ↔ onRim p := by
  change ‖r.val * p.val‖ = 1 ↔ _; rw [norm_mul, Circle.norm_coe, one_mul]; rfl

private lemma boost_rim {l c : ℝ} (h : l ^ 2 + c ^ 2 = 1) (hc : |c| < 1) (hl : l ≠ 0)
    (p : Disk) : onRim (boost h hc p) ↔ onRim p := by
  have test (z : Disk) : onRim z ↔ z.val.re ^ 2 + z.val.im ^ 2 = 1 := by
    rw [squares]
    change ‖z.val‖ = 1 ↔ _; constructor <;> intro w <;> nlinarith [norm_nonneg z.val]
  rw [test, test]
  change
    (l * p.val.re / (1 + c * p.val.im)) ^ 2 + ((p.val.im + c) / (1 + c * p.val.im)) ^ 2 =
        1 ↔
      _
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero _ (denPos hc p).ne')]
  have eq :
    (l * p.val.re) ^ 2 + (p.val.im + c) ^ 2 - (1 + c * p.val.im) ^ 2 =
      l ^ 2 * (p.val.re ^ 2 + p.val.im ^ 2 - 1) :=
    by linear_combination (1 - p.val.im ^ 2) * h
  constructor <;> intro w
  · have e : l ^ 2 * (p.val.re ^ 2 + p.val.im ^ 2 - 1) = 0 := by linarith
    linarith [(mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hl)]
  · rw [w, sub_self, mul_zero] at eq; linarith

@[expose]
def diameter (t : unitInterval) : Disk :=
  ⟨⟨2 * t.val - 1, 0⟩,
    memDisk
      (by have w := mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2); nlinarith)⟩

/-- **Straightening two marked boundary points and their chord in the closed disk.**

For any two distinct ordered points $u,v$ of the unit circle, a homeomorphism of the closed
disk carries $-1,1$ to $u,v$. It preserves the boundary in both directions and sends the
diameter at parameter $t$ to the straight chord point $(1-t)u+tv$.

Source: Derived here for the non-retraction posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.1,
Exercise 16(e), printed p. 39. -/
lemma exists_chart (u v : Circle) (ne : u ≠ v) :
    ∃ e : Disk ≃ₜ Disk,
      e left = rimPoint u ∧
        e right = rimPoint v ∧
          (∀ x, onRim (e x) ↔ onRim x) ∧
            ∀ t : unitInterval,
              (e (diameter t)).val = (1 - (t.val : ℂ)) * u.val + (t.val : ℂ) * v.val := by
  let z := v.val - u.val
  have nz : z ≠ 0 := sub_ne_zero.mpr (fun h ↦ ne (Subtype.ext h.symm))
  let r : Circle :=
    ⟨z / (‖z‖ : ℂ), by
      change dist _ 0 = 1
      rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr nz)]⟩
  let p := (rotate r).symm (rimPoint u); let q := (rotate r).symm (rimPoint v)
  have diff : q.val - p.val = (‖z‖ : ℂ) := by
    change ((r⁻¹ : Circle) : ℂ) * v.val - ((r⁻¹ : Circle) : ℂ) * u.val = _
    rw [← mul_sub]; change ((z / (‖z‖ : ℂ))⁻¹) * z = _
    field_simp [nz, show (‖z‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr nz]
  have hy : q.val.im = p.val.im := by
    have h := congrArg Complex.im diff
    change q.val.im - p.val.im = 0 at h; linarith
  have hx : p.val.re < q.val.re := by
    have h := congrArg Complex.re diff
    change q.val.re - p.val.re = ‖z‖ at h; linarith [norm_pos_iff.mpr nz]
  have normed (w : Circle) : onRim ((rotate r).symm (rimPoint w)) :=
    (rotate_rim _ _).mp (by rw [(rotate r).apply_symm_apply]; exact Circle.norm_coe w)
  have hp := squares p.val; rw [show ‖p.val‖ = 1 from normed u, one_pow] at hp
  have hq := squares q.val; rw [show ‖q.val‖ = 1 from normed v, one_pow, hy] at hq
  have neg : p.val.re = -q.val.re :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp
          (by linarith : p.val.re ^ 2 = q.val.re ^ 2)).resolve_left
      hx.ne
  have hl : 0 < q.val.re := by linarith
  have hc : |p.val.im| < 1 := by
    rw [abs_lt]
    constructor <;>
      nlinarith [sq_pos_of_pos hl, sq_nonneg (p.val.im - 1), sq_nonneg (p.val.im + 1)]
  let b := bend hq hc hl.ne'
  have el : b left = p := by
    apply Subtype.ext; apply Complex.ext
    · change q.val.re * (-1 : ℂ).re / (1 + p.val.im * (-1 : ℂ).im) = p.val.re
      simpa using neg.symm
    · change ((-1 : ℂ).im + p.val.im) / (1 + p.val.im * (-1 : ℂ).im) = p.val.im; simp
  have er : b right = q := by
    apply Subtype.ext; apply Complex.ext
    · change q.val.re * 1 / (1 + p.val.im * 0) = q.val.re; ring
    · change (0 + p.val.im) / (1 + p.val.im * 0) = q.val.im; rw [hy]; ring
  have L : rotate r (b left) = rimPoint u :=
    (congrArg (rotate r) el).trans ((rotate r).apply_symm_apply _)
  have R : rotate r (b right) = rimPoint v :=
    (congrArg (rotate r) er).trans ((rotate r).apply_symm_apply _)
  refine
    ⟨b.trans (rotate r), L, R, fun x ↦ (rotate_rim r _).trans (boost_rim hq hc hl.ne' x),
      ?_⟩
  intro t
  have l : r.val * (b left).val = u.val := congrArg Subtype.val L
  have v' : r.val * (b right).val = v.val := congrArg Subtype.val R
  rw [← l, ← v']; change r.val * (b (diameter t)).val = _; rw [el, er]
  have e : (b (diameter t)).val = (1 - (t.val : ℂ)) * p.val + (t.val : ℂ) * q.val :=
    by
    apply Complex.ext
    · change q.val.re * (2 * t.val - 1) / (1 + p.val.im * 0) = _
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
        Complex.ofReal_re, Complex.sub_im, Complex.one_im, Complex.ofReal_im, neg,
        sub_self]
      ring
    · change (0 + p.val.im) / (1 + p.val.im * 0) = _
      simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.one_re,
        Complex.ofReal_re, Complex.sub_im, Complex.one_im, Complex.ofReal_im, hy]
      ring
  rw [e]; ring

end PinchedDisk
