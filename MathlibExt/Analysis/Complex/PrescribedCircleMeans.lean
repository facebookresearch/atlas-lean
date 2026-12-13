/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Tactic.Linarith

/-!
# Representing an interior point by a circle path with prescribed endpoints

A change of speed can add part of a period without altering any time average. Applied to a
boundary parametrization of a disc automorphism, this lets us specify the initial and final
circle values independently while retaining the holomorphic mean-value identity.
-/

public section

open Set Complex Real Metric MeasureTheory intervalIntegral
open scoped ComplexConjugate Topology

namespace MathlibExt.CirclePathMean

/-- **An extra fraction of a period can be traversed without changing any periodic average.**
For $0\le d\le1$ there is a continuous strictly increasing clock $T$ from $T(0)=0$ to
$T(1)=1+d$ such that $\int_0^1 H(T(t))\,dt=\int_0^1 H(t)\,dt$ for every continuous
one-periodic function $H$ with values in a real normed space. The integrals are Bochner integrals,
taken to be zero when the target space is not complete.

Source: proved here. -/
theorem exists_period_preserving_clock {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℝ} (hd : d ∈ Icc 0 1) : ∃ T : ℝ → ℝ, Continuous T ∧ StrictMono T ∧ T 0 = 0 ∧
      T 1 = 1+d ∧ ∀ H : ℝ → E, Continuous H → Function.Periodic H 1 →
        (∫ t in (0 : ℝ)..1, H (T t)) = ∫ t in (0 : ℝ)..1, H t := by
  obtain ⟨d0, d1⟩ := hd
  let a := d/2
  let b := 1-d/2
  have h₁ : 0 ≤ a := by dsimp [a]; linarith
  have h₂ : a ≤ b := by dsimp [a,b]; linarith
  have h₃ : b ≤ 1 := by dsimp [b]; linarith
  let T := fun t : ℝ ↦ t + min t a + max (t-b) 0
  have hT : Continuous T := by dsimp [T]; fun_prop
  have e₁ (t : ℝ) (h : t ≤ a) : T t = 2*t := by
    simp [T, min_eq_left h, max_eq_right (sub_nonpos.mpr (h.trans h₂))]; ring
  have e₂ (t : ℝ) (h : t ∈ Icc a b) : T t = t+a := by
    simp [T, min_eq_right h.1, max_eq_right (sub_nonpos.mpr h.2)]
  have e₃ (t : ℝ) (h : b ≤ t) : T t = 2*t+(d-2)+1 := by
    simp only [T, min_eq_right (h₂.trans h), max_eq_left (sub_nonneg.mpr h), a, b]; ring
  refine ⟨T, hT, ?_, by rw [e₁ 0 h₁]; ring, by rw [e₃ 1 h₃]; ring, ?_⟩
  · intro x y h; exact add_lt_add_of_lt_of_le
      (add_lt_add_of_lt_of_le h (min_le_min_right a h.le)) (max_le_max_right 0 (by linarith))
  · intro H hc hper
    have A : (∫ t in 0..a, H (T t)) = (2 : ℝ)⁻¹ • ∫ t in 0..d, H t := by
      calc
        _ = ∫ t in 0..a, H (2*t) := integral_congr fun t ht ↦ by
          rw [e₁ t ((uIcc_of_le h₁ ▸ ht).2)]
        _ = _ := by
          rw [integral_comp_mul_left H (by norm_num : (2 : ℝ) ≠ 0), mul_zero,
            show 2*a = d by dsimp [a]; ring]
    have B : (∫ t in a..b, H (T t)) = ∫ t in d..1, H t := by
      calc
        _ = ∫ t in a..b, H (t+a) := integral_congr fun t ht ↦ by rw [e₂ t (uIcc_of_le h₂ ▸ ht)]
        _ = _ := by rw [integral_comp_add_right H]; congr 1 <;> dsimp [a,b] <;> ring
    have C : (∫ t in b..1, H (T t)) = (2 : ℝ)⁻¹ • ∫ t in 0..d, H t := by
      calc
        _ = ∫ t in b..1, H (2*t+(d-2)) := integral_congr fun t ht ↦ by
          rw [e₃ t ((uIcc_of_le h₃ ▸ ht).1), hper]
        _ = _ := by
          rw [integral_comp_mul_add H (by norm_num : (2 : ℝ) ≠ 0)]
          rw [show 2*b+(d-2) = 0 by dsimp [b]; ring, show 2*1+(d-2) = d by ring]
    have J : Continuous (fun t ↦ H (T t)) := hc.comp hT
    rw [← integral_add_adjacent_intervals (b := b) (J.intervalIntegrable ..)
      (J.intervalIntegrable ..), ← integral_add_adjacent_intervals (b := a)
      (J.intervalIntegrable ..) (J.intervalIntegrable ..), A, B, C,
      ← integral_add_adjacent_intervals (a := 0) (b := d) (c := 1)
        (hc.intervalIntegrable ..) (hc.intervalIntegrable ..)]
    module

private noncomputable def shift (a w : ℂ) := (w+a)/(1+conj a*w)

private lemma den {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) : 1+conj a*w ≠ 0 := by
  have h : ‖conj a*w‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]; exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans_lt ha
  intro hz; have he : conj a*w = -1 := by linear_combination hz
  simp [he] at h

private lemma shift_sphere {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ = 1) : ‖shift a w‖ = 1 := by
  have h := Complex.norm_canonicalFactor_eval_circle_eq_one (R := 1) (w := -a) (z := w)
    (by simpa [mem_ball_zero_iff] using ha) (by simpa [mem_sphere_zero_iff_norm] using hw)
  have eq : (Complex.canonicalFactor 1 (-a) w)⁻¹ = shift a w := by
    simp [Complex.canonicalFactor_apply, shift, div_eq_mul_inv, mul_comm]
  rw [← eq, norm_inv, h, inv_one]

private lemma shift_ball {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) : ‖shift a w‖ < 1 := by
  rw [shift, norm_div, div_lt_one (norm_pos_iff.mpr (den ha hw.le))]
  have c : Complex.normSq (1+conj a*w) - Complex.normSq (w+a) =
      (1-Complex.normSq a)*(1-Complex.normSq w) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq] at c
  nlinarith [mul_pos (show 0 < 1-‖a‖^2 by nlinarith [norm_nonneg a])
    (show 0 < 1-‖w‖^2 by nlinarith [norm_nonneg w]), norm_nonneg (1+conj a*w), norm_nonneg (w+a)]

private lemma shift_inverse {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ = 1) :
    shift a (shift (-a) w) = w := by
  have hh : ‖-a‖ < 1 := by simpa using ha
  have h₁ := den hh hw.le; have h₂ := den ha (shift_sphere hh hw).le
  rw [shift, div_eq_iff h₂]; dsimp [shift] at *
  simp only [map_neg, neg_mul, ← sub_eq_add_neg] at h₁ ⊢
  generalize hz : conj a*w = z at h₁ ⊢
  have hh' : (w-a)/(1-z) * (1-z) = w-a := div_mul_cancel₀ _ h₁
  apply mul_right_cancel₀ h₁
  linear_combination (1-w*conj a) * hh' + (a-w) * hz

/-- **A circle path with prescribed endpoints represents holomorphic evaluation.**
Fix $|a|<1$ and two arbitrary unit complex numbers $u,v$. There is one continuous circle-valued
path $g$ with $g(0)=u$ and $g(1)=v$ such that $\int_0^1 F(g(t))\,dt=F(a)$ for every function
$F$ holomorphic on the open unit disc and continuous on its closure.

Source: proved here. -/
theorem exists_representing_path {a u v : ℂ} (ha : ‖a‖ < 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ g : ℝ → ℂ, Continuous g ∧ g 0 = u ∧ g 1 = v ∧ (∀ t, ‖g t‖ = 1) ∧
      ∀ F : ℂ → ℂ, DiffContOnCl ℂ F (ball 0 1) → (∫ t in (0 : ℝ)..1, F (g t)) = F a := by
  let r := shift (-a) u
  let s := shift (-a) v
  have hr : ‖r‖ = 1 := shift_sphere (by simpa using ha) hu
  have hs : ‖s‖ = 1 := shift_sphere (by simpa using ha) hv
  have hr0 : r ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; norm_num)
  let M := fun w : ℂ ↦ shift a (r*w)
  have onDisk : DifferentiableOn ℂ M (closedBall 0 1) := by
    intro w hw; apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.fun_div (by fun_prop) (by fun_prop)
    apply den ha; simpa [norm_mul, hr] using (mem_closedBall_zero_iff.mp hw)
  have dc : DiffContOnCl ℂ M (ball 0 1) := by
    apply DifferentiableOn.diffContOnCl; rwa [closure_ball _ one_ne_zero]
  have maps : MapsTo M (ball 0 1) (ball 0 1) := fun w hw ↦ mem_ball_zero_iff.mpr
    (shift_ball ha (by simpa [norm_mul, hr] using (mem_ball_zero_iff.mp hw)))
  have bd (w : ℂ) (hw : ‖w‖ = 1) : ‖M w‖ = 1 := shift_sphere ha (by simp [hw, hr])
  let c := fun t : ℝ ↦ circleMap 0 1 (2*π*t)
  have cn (t : ℝ) : ‖c t‖ = 1 := by simp [c, norm_circleMap_zero]
  have cc : Continuous c := (continuous_circleMap ..).comp (by fun_prop)
  have cp : Function.Periodic c 1 := by
    intro t; dsimp [c]; rw [mul_add, mul_one, periodic_circleMap]
  have cs : s/r ∈ circleMap 0 1 '' Ioc 0 (2*π) := by
    rw [image_circleMap_Ioc, mem_sphere_zero_iff_norm]; simp [hr, hs]
  obtain ⟨θ, hθ, eqθ⟩ := cs
  let d := θ/(2*π)
  have hd : d ∈ Icc 0 1 := ⟨div_nonneg hθ.1.le two_pi_pos.le, (div_le_one two_pi_pos).mpr hθ.2⟩
  have endpt : M (c d) = v := by
    dsimp [c,d]; rw [show 2*π*(θ/(2*π)) = θ by field_simp, eqθ]
    change shift a (r*(s/r)) = v
    rw [mul_comm r, div_mul_cancel₀ _ hr0]; exact shift_inverse ha hv
  obtain ⟨T, ct, _, zt, ot, avg⟩ := exists_period_preserving_clock (E := ℂ) hd
  have mc : Continuous (M ∘ c) := onDisk.continuousOn.comp_continuous cc
    (fun t ↦ mem_closedBall_zero_iff.mpr (cn t).le)
  refine ⟨fun t ↦ M (c (T t)), mc.comp ct, ?_, ?_, fun t ↦ bd _ (cn _), ?_⟩
  · change M (c (T 0)) = u; rw [zt]; simpa [c, circleMap, M, r] using shift_inverse ha hu
  · change M (c (T 1)) = v; rw [ot, add_comm, cp]; exact endpt
  · intro F hF
    let H := F ∘ M ∘ c
    have Hcont : Continuous H := hF.2.comp_continuous mc (fun t ↦ by
      rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.mpr (bd _ (cn _)).le)
    change (∫ t in (0 : ℝ)..1, H (T t)) = F a
    rw [avg H Hcont ((cp.comp M).comp F)]
    have val := DiffContOnCl.circleAverage (R := 1) (c := 0) (f := F ∘ M)
      (by simpa only [abs_one] using hF.comp dc maps)
    change (∫ t in (0 : ℝ)..1, (fun θ ↦ F (M (circleMap 0 1 θ))) (2*π*t)) = F a
    rw [integral_comp_mul_left (fun θ ↦ F (M (circleMap 0 1 θ))) two_pi_pos.ne', mul_zero, mul_one]
    simpa [Real.circleAverage, M, shift, Function.comp_def] using val

/-- **Fixed-endpoint circle paths attain the open disc and at most one boundary mean.**
Given unit complex numbers $u,v$, a point $a$ is the mean on $[0,1]$ of a continuous unit-circle
path from $u$ to $v$ exactly when $|a|<1$ or $u=v=a$.

Source: proved here. -/
theorem attainable_mean_iff {u v a : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (∃ g : ℝ → ℂ, Continuous g ∧ g 0 = u ∧ g 1 = v ∧ (∀ t, ‖g t‖ = 1) ∧
      (∫ t in (0 : ℝ)..1, g t) = a) ↔ ‖a‖ < 1 ∨ (u = a ∧ v = a) := by
  constructor
  · rintro ⟨g, hc, h0, h1, hg, hmean⟩
    have le : ‖a‖ ≤ 1 := by
      rw [← hmean]
      simpa using norm_integral_le_of_norm_le_const
        (a := 0) (b := 1) (C := 1) (fun t _ ↦ (hg t).le)
    rcases le.lt_or_eq with hi | he
    · exact Or.inl hi
    right
    let p := fun t ↦ (g t * conj a).re
    have cont : Continuous p := Complex.continuous_re.comp (hc.mul continuous_const)
    have p_le (t : ℝ) : p t ≤ 1 := by
      change (g t * conj a).re ≤ 1
      simpa only [norm_mul, Complex.norm_conj, he, hg, one_mul] using
        Complex.re_le_norm (g t * conj a)
    have hp : (∫ t in (0 : ℝ)..1, p t) = 1 := by
      change (∫ t in (0 : ℝ)..1, reCLM (g t * conj a)) = 1
      have hi : IntervalIntegrable (fun t ↦ g t * conj a) volume 0 1 :=
        (hc.mul continuous_const).intervalIntegrable ..
      rw [reCLM.intervalIntegral_comp_comm hi, intervalIntegral.integral_mul_const,
        hmean, Complex.mul_conj, reCLM_apply, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, he, one_pow]
    have rigid (t : ℝ) (ht : t ∈ Icc 0 1) : g t = a := by
      have peq : p t = 1 := by
        by_contra! hn
        have H := integral_lt_integral_of_continuousOn_of_le_of_exists_lt
          (zero_lt_one : (0 : ℝ) < 1) cont.continuousOn (continuousOn_const (c := (1 : ℝ)))
          (fun x _ ↦ p_le x) ⟨t, ht, lt_of_le_of_ne (p_le t) hn⟩
        simp [hp] at H
      apply sub_eq_zero.mp; apply Complex.normSq_eq_zero.mp
      rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hg, he]
      change (1 : ℝ)^2 + 1^2 - 2 * p t = 0; rw [peq]; norm_num
    exact ⟨h0 ▸ rigid 0 (by simp), h1 ▸ rigid 1 (by simp)⟩
  · rintro (hi | ⟨rfl, rfl⟩)
    · obtain ⟨g, hc, h0, h1, hg, hF⟩ := exists_representing_path hi hu hv
      exact ⟨g, hc, h0, h1, hg, hF id (differentiable_id.diffContOnCl)⟩
    · exact ⟨fun _ ↦ v, continuous_const, rfl, rfl, fun _ ↦ hv, by simp⟩

end MathlibExt.CirclePathMean
