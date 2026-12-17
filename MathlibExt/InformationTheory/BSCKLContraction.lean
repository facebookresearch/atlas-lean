/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace InformationTheory

open Real Set

/-- **Sharp relative-entropy contraction for a binary symmetric channel.**
Flip a bit independently with probability $0<d<1$ and write $T(p)=d+(1-2d)p$ for the output
bias at input bias $p$. For any real $c$, the inequality $D(T(p)\Vert T(q))\le cD(p\Vert q)$
holds for every $p\in[0,1]$ and $q\in(0,1)$ exactly when $c\ge(1-2d)^2$. Here $D$ is binary
relative entropy in nats and a zero numerator contributes zero. Neither input law is required
to be the fair bit.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §33.2, Example 33.2, p. 633, for KL divergence.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem bsc_kl_contraction {d : ℝ} (hd : d ∈ Ioo 0 1) (c : ℝ) :
    let T := fun p : ℝ => d+(1-2*d)*p
    let D := fun p q : ℝ => p*log (p/q)+(1-p)*log ((1-p)/(1-q))
    (∀ p ∈ Icc (0:ℝ) 1, ∀ q ∈ Ioo (0:ℝ) 1, D (T p) (T q) ≤ c*D p q) ↔ (1-2*d)^2 ≤ c := by
  intro T D
  let a := 1-2*d
  let f := fun x : ℝ => -binEntropy x
  let l := fun x : ℝ => log x-log (1-x)
  let k := fun x : ℝ => 1/(x*(1-x))
  let F := fun x => c*f x-f (T x)
  let g := fun x => c*l x-a*l (T x)
  have stable (x) (hx : x ∈ Icc (0:ℝ) 1) : T x ∈ Ioo (0:ℝ) 1 := by
    obtain ⟨x0,x1⟩ := hx; obtain ⟨d0,d1⟩ := hd; dsimp [T]; constructor <;>
      nlinarith [mul_nonneg x0 (sub_nonneg.mpr d1.le),mul_nonneg (sub_nonneg.mpr x1) d0.le,
        mul_pos d0 (sub_pos.mpr d1),mul_nonneg x0 d0.le,
        mul_nonneg (sub_nonneg.mpr x1) (sub_nonneg.mpr d1.le)]
  have ft x (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt f (l x) x := by
    have h := (hasDerivAt_binEntropy hx.1.ne' hx.2.ne).neg
    convert h using 1; dsimp [l]; ring
  have ld x (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt l (k x) x := by
    have h := (hasDerivAt_log hx.1.ne').sub
      (((hasDerivAt_id x).const_sub 1).log (sub_ne_zero.mpr hx.2.ne'))
    change HasDerivAt l _ x at h; convert h using 1; dsimp [k]
    field_simp [hx.1.ne',sub_ne_zero.mpr hx.2.ne']; ring
  have td x : HasDerivAt T a x := by
    simpa [T,a] using ((hasDerivAt_id x).const_mul (1-2*d)).const_add d
  have fd x (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt F (g x) x := by
    have h := ((ft x hx).const_mul c).sub ((ft _ (stable x ⟨hx.1.le,hx.2.le⟩)).comp x (td x))
    change HasDerivAt F _ x at h; simpa [g,mul_comm a] using h
  have gd x (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt g (c*k x-a^2*k (T x)) x := by
    have h := ((ld x hx).const_mul c).sub
      (((ld _ (stable x ⟨hx.1.le,hx.2.le⟩)).comp x (td x)).const_mul a)
    change HasDerivAt g _ x at h; convert h using 1; ring
  have identity (p q) (hq : q ∈ Ioo (0:ℝ) 1) : D p q = f p-f q-l q*(p-q) := by
    have cancel (x y : ℝ) (hy : y ≠ 0) : x*log (x/y) = x*log x-x*log y := by
      by_cases hx : x=0
      · simp [hx]
      · rw [log_div hx hy]; ring
    dsimp only [D,f,l]; simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
    rw [cancel _ _ hq.1.ne',cancel _ _ (sub_ne_zero.mpr hq.2.ne')]; ring
  have gap p q (hq : q ∈ Ioo (0:ℝ) 1) : c*D p q-D (T p) (T q) = F p-F q-g q*(p-q) := by
    rw [identity _ _ hq,identity _ _ (stable q ⟨hq.1.le,hq.2.le⟩)]
    have e : T p-T q = a*(p-q) := by dsimp [T,a]; ring
    dsimp only [F,g]; rw [e]; ring
  constructor
  · intro H
    have mono : MonotoneOn g (Ioo 0 1) := by
      intro x hx y hy hxy; rcases hxy.eq_or_lt with rfl | h; · rfl
      have l1 := sub_nonneg.mpr (H y ⟨hy.1.le,hy.2.le⟩ x hx)
      have l2 := sub_nonneg.mpr (H x ⟨hx.1.le,hx.2.le⟩ y hy)
      rw [gap _ _ hx] at l1; rw [gap _ _ hy] at l2
      exact le_of_not_gt (fun z => by nlinarith [mul_pos (sub_pos.mpr z) (sub_pos.mpr h)])
    have hq : (1/2:ℝ) ∈ Ioo 0 1 := ⟨by norm_num,by norm_num⟩
    have h := mono.derivWithin_nonneg (x := 1/2)
    rw [(gd _ hq).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffOn _ hq),
      show T (1/2) = 1/2 by dsimp [T]; ring] at h
    norm_num [k] at h; linarith
  · intro hc
    have conv : ConvexOn ℝ (Icc 0 1) F := by
      apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) (f' := g)
        (f'' := fun x => c*k x-a^2*k (T x))
      · dsimp [F,f,T]; fun_prop
      · intro x hx; rw [interior_Icc] at hx; exact (fd x hx).hasDerivWithinAt
      · intro x hx; rw [interior_Icc] at hx; exact (gd x hx).hasDerivWithinAt
      · intro x hx; rw [interior_Icc] at hx; have ty := stable x ⟨hx.1.le,hx.2.le⟩
        have factor : T x*(1-T x)-x*(1-x) = d*(1-d)*(1-2*x)^2 := by dsimp [T]; ring
        have mono : k (T x) ≤ k x := one_div_le_one_div_of_le (mul_pos hx.1 (sub_pos.mpr hx.2))
          (by nlinarith [mul_nonneg (mul_pos hd.1 (sub_pos.mpr hd.2)).le (sq_nonneg (1-2*x))])
        exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left mono (sq_nonneg a)).trans
          (mul_le_mul_of_nonneg_right hc (one_div_pos.mpr (mul_pos hx.1 (sub_pos.mpr hx.2))).le))
    intro p hp q hq; apply sub_nonneg.mp; rw [gap _ _ hq]
    rcases lt_trichotomy p q with h | rfl | h
    · have s := conv.slope_le_of_hasDerivAt hp ⟨hq.1.le,hq.2.le⟩ h (fd q hq)
      rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at s; linarith
    · simp
    · have s := conv.le_slope_of_hasDerivAt ⟨hq.1.le,hq.2.le⟩ hp h (fd q hq)
      rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at s; linarith

end InformationTheory
