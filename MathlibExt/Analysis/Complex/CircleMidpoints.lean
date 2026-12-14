/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Midpoints of two circle-valued functions

For a continuous function into the closed unit disk, an exact midpoint representation amounts
to choosing a continuous unit perpendicular on the preimage of the open disk. No boundary
choice is needed. With a strictly positive continuous error tolerance, approximating the
function by such midpoints is equivalent to approximating it by a nowhere-zero function at
the same tolerance. The two unit-modulus functions receive equal weights.
-/

public section
noncomputable section

open Complex Set Filter
open scoped Topology ComplexConjugate

namespace MathlibExt.CircleMidpoints

variable {X : Type*} [TopologicalSpace X]

private abbrev mid (u v : ℂ) := (u + v) / 2
private def phase (z : ℂ) := z / (‖z‖ : ℂ)
private lemma norm_phase {z : ℂ} (hz : z ≠ 0) : ‖phase z‖ = 1 := by
  simp [phase, norm_ne_zero_iff.mpr hz]

private lemma plane (z w : ℂ) : ‖z+w‖^2 = ‖z‖^2 + ‖w‖^2 + 2*(z * conj w).re := by
  simp only [Complex.sq_norm, Complex.normSq_add]

private lemma perp_mid {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (mid u v * conj (phase (u-v))).re = 0 := by
  have h : ((u+v) * conj (u-v)).re = 0 := by
    simp only [map_sub, mul_sub, add_mul, Complex.mul_conj, Complex.sub_re, Complex.add_re,
      Complex.ofReal_re, ← Complex.sq_norm, hu, hv, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  have e : mid u v * conj (phase (u-v)) = ((u+v) * conj (u-v)) / ((2*‖u-v‖ : ℝ) : ℂ) := by
    simp [phase, mid, div_eq_mul_inv]; ring
  rw [e, Complex.div_ofReal_re, h, zero_div]

private lemma build_pair (f n : X → ℂ) (hf : Continuous f) (small : ∀ x, ‖f x‖ ≤ 1)
    (hn : ContinuousOn n {x | ‖f x‖ < 1})
    (unit : ∀ x, ‖f x‖ < 1 → ‖n x‖ = 1) (orth : ∀ x, ‖f x‖ < 1 → (f x * conj (n x)).re = 0) :
    ∃ u v : X → ℂ, Continuous u ∧ Continuous v ∧
      ∀ x, ‖u x‖ = 1 ∧ ‖v x‖ = 1 ∧ f x = mid (u x) (v x) := by
  let r x := Real.sqrt (1 - ‖f x‖^2)
  let w x := (r x : ℂ) * n x
  have cr : Continuous r := by dsimp [r]; fun_prop
  have nr x : ‖w x‖ = r x := by
    dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    by_cases h : ‖f x‖ < 1
    · simp [unit x h, r]
    · have h' := le_antisymm (small x) (le_of_not_gt h); simp [r, h']
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases h : ‖f x‖ < 1
    · apply ContinuousAt.mul (Complex.continuous_ofReal.comp cr).continuousAt
      exact hn.continuousAt ((isOpen_lt hf.norm continuous_const).mem_nhds h)
    · have h' := le_antisymm (small x) (le_of_not_gt h)
      have rz : r x = 0 := by simp [r, h']
      have wz : w x = 0 := norm_eq_zero.mp ((nr x).trans rz)
      change Tendsto w (𝓝 x) (𝓝 (w x)); rw [wz]
      exact squeeze_zero_norm (fun y ↦ (nr y).le) (rz ▸ cr.continuousAt.tendsto)
  refine ⟨fun x ↦ f x + w x, fun x ↦ f x - w x, hf.add cw, hf.sub cw, fun x ↦ ?_⟩
  have dot : (f x * conj (w x)).re = 0 := by
    by_cases h : ‖f x‖ < 1
    · have eq : f x * conj (w x) = (r x : ℂ) * (f x * conj (n x)) := by
        simp [w]; ring
      rw [eq]; simp [orth x h]
    · have h' := le_antisymm (small x) (le_of_not_gt h); simp [w, r, h']
  have sq := Real.sq_sqrt (show 0 ≤ 1-‖f x‖^2 by nlinarith [small x, norm_nonneg (f x)])
  have plus := plane (f x) (w x); rw [nr, dot] at plus
  have minus := plane (f x) (-w x)
  rw [← sub_eq_add_neg, norm_neg, map_neg, mul_neg, neg_re, dot, nr] at minus
  change r x ^ 2 = _ at sq
  exact ⟨by nlinarith [norm_nonneg (f x+w x)], by nlinarith [norm_nonneg (f x-w x)], by ring⟩

/-- **A continuous midpoint exists exactly when unit perpendiculars can be chosen off saturation.**
Let $f$ be a continuous complex function of modulus at most one. It is the midpoint of two
continuous unit-modulus functions exactly when, on the open set where $|f|<1$, one can choose
a continuous unit vector perpendicular to $f$. At a zero the vector may point in any direction,
but the choice must remain continuous there. No compatibility data are prescribed where $|f|=1$.

Source: proved here. -/
theorem exact_iff (f : X → ℂ) (hf : Continuous f) (small : ∀ x, ‖f x‖ ≤ 1) :
    (∃ u v : X → ℂ, Continuous u ∧ Continuous v ∧
      ∀ x, ‖u x‖ = 1 ∧ ‖v x‖ = 1 ∧ f x = (u x + v x)/2) ↔
      ∃ n : X → ℂ, ContinuousOn n {x | ‖f x‖ < 1} ∧ ∀ x, ‖f x‖ < 1 →
        ‖n x‖ = 1 ∧ (f x * conj (n x)).re = 0 := by
  constructor
  · rintro ⟨u, v, hu, hv, eq⟩
    have nz x (h : ‖f x‖ < 1) : u x - v x ≠ 0 := by
      intro he; have e := (eq x).2.2; rw [sub_eq_zero.mp he] at e
      have e' : f x = v x := by rw [e]; ring
      rw [e', (eq x).2.1] at h; exact lt_irrefl _ h
    refine ⟨fun x ↦ phase (u x-v x), ?_, fun x hx ↦ ⟨norm_phase (nz x hx), ?_⟩⟩
    · apply (hu.sub hv).continuousOn.div
        (Complex.continuous_ofReal.comp (hu.sub hv).norm).continuousOn
      exact fun x hx ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (nz x hx))
    · rw [(eq x).2.2]; exact perp_mid (eq x).1 (eq x).2.1
  · rintro ⟨n, hn, spec⟩; exact build_pair f n hf small hn (fun x h ↦ (spec x h).1)
      (fun x h ↦ (spec x h).2)

private lemma line_distance (z w : ℂ) (hw : ‖w‖ = 1) (a : ℝ) :
    ‖z - ((z * conj w).re : ℂ) * w‖ ≤ ‖z - (a : ℂ) * w‖ := by
  have idw : w * conj w = 1 := by simp [Complex.mul_conj, ← Complex.sq_norm, hw]
  have rot (t : ℝ) : ‖z - (t : ℂ) * w‖ = ‖z * conj w - t‖ := by
    rw [← show (z - (t : ℂ)*w)*conj w = z*conj w - t by rw [sub_mul, mul_assoc, idw, mul_one],
      norm_mul, norm_conj, hw, mul_one]
  rw [rot, rot]; let q := z * conj w
  change ‖q - (q.re : ℂ)‖ ≤ ‖q - (a : ℂ)‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]
  nlinarith [sq_nonneg (q.re - a)]

/-- **Strict approximation by two phases has exactly the same tolerances as avoiding zero.**
Let $f$ be a continuous map into the closed complex unit disk and let $e$ be a continuous real
error budget on the same domain. Two continuous unit-modulus functions have midpoint within
$e(x)$ of $f(x)$, strictly at every $x$, exactly when a continuous nowhere-zero complex function
lies within the same error budget. No compactness or uniform positive margin is required.

Source: proved here. -/
theorem strict_error_iff (f : X → ℂ) (hf : Continuous f) (small : ∀ x, ‖f x‖ ≤ 1)
    (e : X → ℝ) (he : Continuous e) : (∃ u v : X → ℂ, Continuous u ∧ Continuous v ∧
      ∀ x, ‖u x‖ = 1 ∧ ‖v x‖ = 1 ∧ ‖f x - (u x + v x)/2‖ < e x) ↔
    ∃ g : X → ℂ, Continuous g ∧ ∀ x, g x ≠ 0 ∧ ‖f x - g x‖ < e x := by
  constructor
  · rintro ⟨u, v, hu, hv, spec⟩
    let m x := mid (u x) (v x)
    let d x := (e x - ‖f x - m x‖) / 2
    have cm : Continuous m := (hu.add hv).div_const _
    have cd : Continuous d := (he.sub (hf.sub cm).norm).div_const _
    refine ⟨fun x ↦ m x + (d x : ℂ) * u x, cm.add ((Complex.continuous_ofReal.comp cd).mul hu),
      fun x ↦ ?_⟩
    obtain ⟨uu, vv, err⟩ := spec x
    change ‖f x - m x‖ < e x at err
    have pos : 0 < d x := by dsimp only [d]; linarith
    constructor
    · intro zero
      have eq : ((1 + 2*d x : ℝ) : ℂ)*u x = -v x := by
        change (u x + v x)/2 + (d x : ℂ)*u x = 0 at zero
        push_cast; linear_combination 2 * zero
      have H := congrArg norm eq
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), uu, norm_neg, vv] at H
      linarith
    · rw [show f x - (m x + (d x : ℂ)*u x) = (f x-m x) - (d x : ℂ)*u x by ring]
      apply (norm_sub_le ..).trans_lt
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg pos.le, uu, mul_one]
      dsimp only [d]; linarith
  · rintro ⟨g, hg, spec⟩
    let s x := phase (g x)
    have cs : Continuous s := hg.div (Complex.continuous_ofReal.comp hg.norm)
      (fun x ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (spec x).1))
    have us x : ‖s x‖ = 1 := norm_phase (spec x).1
    let a x := (f x * conj (s x)).re
    let m x := (a x : ℂ) * s x
    have ca : Continuous a := Complex.continuous_re.comp (hf.mul (continuous_star.comp cs))
    have cm : Continuous m := (Complex.continuous_ofReal.comp ca).mul cs
    have bound x : ‖m x‖ ≤ 1 := by
      calc ‖m x‖ = |a x| := by simp [m, us, Real.norm_eq_abs]
           _ ≤ ‖f x * conj (s x)‖ := Complex.abs_re_le_norm _
           _ ≤ 1 := by simpa [norm_mul, us] using small x
    obtain ⟨u, v, hu, hv, rep⟩ := (exact_iff m cm bound).mpr (by
      refine ⟨fun x ↦ I * s x, (continuous_const.mul cs).continuousOn, fun x _ ↦ ⟨?_, ?_⟩⟩
      · simp [us]
      · have idw : s x * conj (s x) = 1 := by simp [Complex.mul_conj, ← Complex.sq_norm, us]
        have eq : m x * conj (I*s x) = (a x : ℂ) * conj I * (s x * conj (s x)) := by
          dsimp only [m]; rw [map_mul]; ring
        rw [eq, idw]; simp)
    refine ⟨u, v, hu, hv, fun x ↦ ⟨(rep x).1, (rep x).2.1, ?_⟩⟩
    rw [← (rep x).2.2]
    have idg : (‖g x‖ : ℂ) * s x = g x := by
      dsimp [s, phase]; field_simp [norm_ne_zero_iff.mpr (spec x).1]
    have b := line_distance (f x) (s x) (us x) ‖g x‖
    rw [idg] at b; exact b.trans_lt (spec x).2

end MathlibExt.CircleMidpoints
