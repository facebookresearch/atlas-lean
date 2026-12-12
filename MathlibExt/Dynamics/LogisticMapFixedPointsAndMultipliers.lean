/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import MathlibExt.Dynamics.FixedPointStability
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue


/-!
# Fixed points and multipliers of the logistic map

`MathlibExt.Dynamics.LogisticMapFixedPointsAndMultipliersWanted.logisticMap` is the discrete
logistic map. It preserves the unit interval for parameters between zero and four.

## Main results

* `MathlibExt.Dynamics.LogisticMapFixedPointsAndMultipliersWanted.fixedPoints_and_multipliers`
  classifies the fixed points, computes their multipliers, and proves local asymptotic
  stability for `1 < r < 3` and repulsion for `3 < r ≤ 4`, relative to the unit interval.

## References

R. M. May, “Simple mathematical models with very complicated dynamics”, Nature 261
(1976), p. 460, equations (3), (5), and (6); Y. Vorobets, Dynamical Systems and Chaos,
Lecture 3 (2014), “Classification of fixed points (continued)”,
https://people.tamu.edu/~yvorobets/MATH614-2014A/Lect1-03web.pdf.
-/

@[expose] public section

namespace MathlibExt.Dynamics.LogisticMapFixedPointsAndMultipliersWanted

open Filter Topology

/-- For real $r$ and $x$, the discrete logistic map is $f_r(x)=rx(1-x)$. -/
noncomputable def logisticMap (r x : ℝ) : ℝ := r * x * (1 - x)

private theorem fixed_relation (r p : ℝ) (hp : p ≠ 0)
    (h : Function.IsFixedPt (logisticMap r) p) : r * (1 - p) = 1 := by
  change r * p * (1 - p) = p at h
  have hz : p * (r * (1 - p) - 1) = 0 := by nlinarith [h]
  have := (mul_eq_zero.mp hz).resolve_left hp
  linarith

private theorem logistic_derivative (r p : ℝ) :
    HasDerivAt (logisticMap r) (r * (1 - 2 * p)) p := by
  convert ((hasDerivAt_id p).const_mul r).mul
    ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)) using 1
  · rfl
  · change r * (1 - 2 * p) = r * 1 * (1 - p) + r * p * (0 - 1)
    ring

private theorem interval_preservation (r : ℝ) (hr0 : 0 ≤ r) (hr4 : r ≤ 4) :
    Set.MapsTo (logisticMap r) (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro x hx
  have h0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have h4 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  change 0 ≤ r * x * (1 - x) ∧ r * x * (1 - x) ≤ 1
  constructor
  · nlinarith [mul_nonneg hr0 h0]
  · calc r * x * (1 - x) = r * (x * (1 - x)) := by ring
         _ ≤ 4 * (1 / 4) := mul_le_mul hr4 h4 h0 (by norm_num)
         _ = 1 := by norm_num

private theorem fixed_classification (r p : ℝ) (hp : p ≠ 0)
    (h : Function.IsFixedPt (logisticMap r) p) :
    p = 1 - 1 / r ∧ HasDerivAt (logisticMap r) (2 - r) p := by
  have hrel := fixed_relation r p hp h
  have hr : r ≠ 0 := by intro hz; simp [hz] at hrel
  constructor
  · apply (mul_left_cancel₀ hr)
    field_simp
    nlinarith [hrel]
  · convert logistic_derivative r p using 1
    nlinarith [hrel]

private theorem nonzero_exists (r : ℝ) (hr0 : 0 ≤ r) :
    (∃ p ∈ Set.Icc (0 : ℝ) 1, p ≠ 0 ∧ Function.IsFixedPt (logisticMap r) p) ↔
      1 < r := by
  constructor
  · rintro ⟨p, hpI, hp, hfix⟩
    have hrel := fixed_relation r p hp hfix
    have hpos : 0 < p := lt_of_le_of_ne hpI.1 (Ne.symm hp)
    by_contra hle
    have hr1 : r ≤ 1 := le_of_not_gt hle
    have hrpos : 0 < r := by
      have hrne : r ≠ 0 := by intro hz; simp [hz] at hrel
      exact lt_of_le_of_ne hr0 (Ne.symm hrne)
    nlinarith [mul_pos hrpos hpos]
  · intro hr
    have hrpos : 0 < r := by linarith
    have hrne := ne_of_gt hrpos
    have hinv : 1 / r < 1 := (div_lt_one hrpos).2 hr
    have hinvpos : 0 < 1 / r := one_div_pos.mpr hrpos
    refine ⟨1 - 1 / r, ⟨by linarith, by linarith⟩, by linarith, ?_⟩
    change r * (1 - 1 / r) * (1 - (1 - 1 / r)) = 1 - 1 / r
    field_simp
    ring

private theorem distance_identity (r p y : ℝ)
    (hfix : Function.IsFixedPt (logisticMap r) p) (hrel : r * (1 - p) = 1) :
    |logisticMap r y - p| = |y - p| * |2 - r - r * (y - p)| := by
  have hfactor : logisticMap r y - p = (y - p) * (r * (1 - y - p)) := by
    calc logisticMap r y - p = logisticMap r y - logisticMap r p := by rw [hfix]
         _ = (y - p) * (r * (1 - y - p)) := by unfold logisticMap; ring
  have hc : r * (1 - y - p) = 2 - r - r * (y - p) := by nlinarith [hrel]
  rw [hfactor, hc, abs_mul]

private theorem repelling (r p : ℝ) (hr3 : 3 < r) (hr4 : r ≤ 4)
    (hp : p ≠ 0) (hfix : Function.IsFixedPt (logisticMap r) p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, x ≠ p → |x - p| < δ →
      ∃ n : ℕ, δ ≤ |(logisticMap r)^[n] x - p| := by
  let δ : ℝ := (r - 3) / 8
  let q : ℝ := (r - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hq : 1 < q := by dsimp [q]; linarith
  have hq0 : 0 ≤ q := by linarith
  have hrpos : 0 < r := by linarith
  have hrad : r * δ ≤ (r - 3) / 2 := by
    dsimp [δ]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr4) (sub_nonneg.mpr hr3.le)]
  have hrel := fixed_relation r p hp hfix
  have hstep (y : ℝ) (hy : |y - p| < δ) : q * |y - p| ≤ |logisticMap r y - p| := by
    have hsmall := (abs_lt.mp hy).1
    have hmul := mul_lt_mul_of_pos_left hsmall hrpos
    have hc : q ≤ |2 - r - r * (y - p)| := by
      dsimp [q]
      nlinarith [neg_le_abs (2 - r - r * (y - p))]
    rw [distance_identity r p y hfix hrel, mul_comm q]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  refine ⟨δ, hδ, ?_⟩
  intro x _ hxne _
  by_contra hescape
  have hstay (n : ℕ) : |(logisticMap r)^[n] x - p| < δ :=
    lt_of_not_ge fun hn => hescape ⟨n, hn⟩
  have hbound (n : ℕ) : q ^ n * |x - p| ≤ |(logisticMap r)^[n] x - p| := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      calc q ^ n * q * |x - p| = q * (q ^ n * |x - p|) := by ring
           _ ≤ q * |(logisticMap r)^[n] x - p| := mul_le_mul_of_nonneg_left ih hq0
           _ ≤ |logisticMap r ((logisticMap r)^[n] x) - p| := hstep _ (hstay n)
  have hxpos : 0 < |x - p| := abs_pos.mpr (sub_ne_zero.mpr hxne)
  have hlim : Tendsto (fun n : ℕ => q ^ n * |x - p|) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hq).atTop_mul_const hxpos
  obtain ⟨n, hn⟩ := (hlim.eventually_gt_atTop δ).exists
  exact (not_lt_of_ge (hbound n)) (lt_trans (hstay n) hn)

/-- For $0 \le r \le 4$, let $f_r(x) = r x (1 - x)$ be the logistic map on the real numbers, and
write $f_r^n$ for its $n$-th iterate. Then $f_r$ maps $[0, 1]$ into itself, and $0$ is a fixed point
of $f_r$ with multiplier $f_r'(0) = r$. A fixed point $p \neq 0$ of $f_r$ in $[0, 1]$ exists exactly
when $1 < r$; every such $p$ equals $1 - 1/r$ and has multiplier $f_r'(p) = 2 - r$. For $1 < r < 3$
it is locally asymptotically stable relative to $[0, 1]$: for every $\varepsilon > 0$ there is
$\delta > 0$ such that $|f_r^n(x) - p| < \varepsilon$ for every natural number $n$ and every
$x \in [0, 1]$ with $|x - p| < \delta$, and there is $\delta > 0$ such that $f_r^n(x) \to p$ for
every $x \in [0, 1]$ with $|x - p| < \delta$. For $3 < r \le 4$ it is repelling relative to
$[0, 1]$: there is $\delta > 0$ such that every $x \in [0, 1]$ with $x \neq p$ and
$|x - p| < \delta$ has some natural number $n$ with $|f_r^n(x) - p| \ge \delta$.

Source: R. M. May, “Simple mathematical models with very complicated dynamics”, Nature 261
(1976), p. 460, equations (3), (5), and (6); Y. Vorobets, Dynamical Systems and Chaos,
Lecture 3 (2014), “Classification of fixed points (continued)”,
https://people.tamu.edu/~yvorobets/MATH614-2014A/Lect1-03web.pdf.
-/
public theorem fixedPoints_and_multipliers (r : ℝ) (hr0 : 0 ≤ r) (hr4 : r ≤ 4) :
    Set.MapsTo (logisticMap r) (Set.Icc 0 1) (Set.Icc 0 1) ∧
    Function.IsFixedPt (logisticMap r) 0 ∧
    HasDerivAt (logisticMap r) r 0 ∧
    ((∃ p ∈ Set.Icc (0 : ℝ) 1, p ≠ 0 ∧ Function.IsFixedPt (logisticMap r) p) ↔ 1 < r) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1, p ≠ 0 → Function.IsFixedPt (logisticMap r) p →
      p = 1 - 1 / r ∧
      HasDerivAt (logisticMap r) (2 - r) p ∧
      ((1 < r ∧ r < 3) →
        (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x ∈ Set.Icc (0 : ℝ) 1, |x - p| < δ →
            ∀ n : ℕ, |(logisticMap r)^[n] x - p| < ε) ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, |x - p| < δ →
          Tendsto (fun n : ℕ => (logisticMap r)^[n] x) atTop (𝓝 p))) ∧
      (3 < r → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, x ≠ p → |x - p| < δ →
          ∃ n : ℕ, δ ≤ |(logisticMap r)^[n] x - p|))
 := by
  have hmaps := interval_preservation r hr0 hr4
  refine ⟨hmaps, ?_, ?_, nonzero_exists r hr0, ?_⟩
  · simp [Function.IsFixedPt, logisticMap]
  · simpa using logistic_derivative r 0
  · intro p _ hp hfix
    obtain ⟨heq, hd⟩ := fixed_classification r p hp hfix
    refine ⟨heq, hd, ?_, fun hr3 => repelling r p hr3 hr4 hp hfix⟩
    rintro ⟨hr1, hr3⟩
    have habs : |2 - r| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    simpa only [MathlibExt.Dynamics.FixedPointStability.IsLocallyAsymptoticallyStableOn,
      MathlibExt.Dynamics.FixedPointStability.IsLyapunovStableOn,
      MathlibExt.Dynamics.FixedPointStability.IsLocallyAttractingOn, Real.dist_eq] using
      MathlibExt.Dynamics.FixedPointStability.isLocallyAsymptoticallyStableOn_of_hasDerivAt
        hd hfix habs hmaps

end MathlibExt.Dynamics.LogisticMapFixedPointsAndMultipliersWanted
