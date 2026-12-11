/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.FDivergence
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Analysis.Convex.Deriv

namespace InformationTheory

open Real Set Finset
open MathlibExt.InformationTheory.FDivergence (fDiv)

private lemma contrast (a x : ℝ) (ha : |a| ≤ 1) (hx : |x| ≤ 1) :
    klFun (1+a*x) + klFun (1-a*x) ≤ a^2*(klFun (1+x)+klFun (1-x)) := by
  let G := fun s : ℝ => klFun (1+s)+klFun (1-s)
  let d := fun s : ℝ => log (1+s)-log (1-s)
  let F := fun s : ℝ => a^2*G s-G (a*s)
  let F' := fun s : ℝ => a^2*d s-a*d (a*s)
  have dG (s : ℝ) (hs : |s| < 1) : HasDerivAt G (d s) s := by
    have hb := abs_lt.mp hs
    have h1 := (hasDerivAt_klFun (by linarith [hb.1] : 1+s ≠ 0)).comp s
      ((hasDerivAt_id s).const_add 1)
    have h2 := (hasDerivAt_klFun (by linarith [hb.2] : 1-s ≠ 0)).comp s
      ((hasDerivAt_id s).const_sub 1)
    have hh := h1.add h2
    change HasDerivAt G _ s at hh
    simpa [d,sub_eq_add_neg] using hh
  have dd (s : ℝ) (hs : |s| < 1) : HasDerivAt d (2/(1-s^2)) s := by
    have hb := abs_lt.mp hs
    have hp : 0 < 1+s := by linarith [hb.1]
    have hn : 0 < 1-s := by linarith [hb.2]
    have hh := (((hasDerivAt_id s).const_add 1).log hp.ne').sub
      (((hasDerivAt_id s).const_sub 1).log hn.ne')
    change HasDerivAt d _ s at hh
    convert hh using 1
    dsimp; rw [show 1-s^2 = (1+s)*(1-s) by ring]; field_simp; ring
  have ax (s : ℝ) (hs : |s| < 1) : |a*s| < 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans_lt hs
  have cv : ConvexOn ℝ (Icc (-1) 1) F := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := F')
      (f'' := fun s => a^2*(2/(1-s^2)-2/(1-(a*s)^2))) (convex_Icc _ _)
    · dsimp [F,G]; fun_prop
    · intro s hs; rw [interior_Icc] at hs; have h := abs_lt.mpr hs
      have hh := ((dG s h).const_mul (a^2)).sub (((dG (a*s) (ax s h)).comp s
        ((hasDerivAt_id s).const_mul a)))
      change HasDerivAt F _ s at hh
      simpa [F',mul_comm] using hh.hasDerivWithinAt (s := interior (Icc (-1) 1))
    · intro s hs; rw [interior_Icc] at hs; have h := abs_lt.mpr hs
      have hh := ((dd s h).const_mul (a^2)).sub ((((dd (a*s) (ax s h)).comp s
        ((hasDerivAt_id s).const_mul a))).const_mul a)
      change HasDerivAt F' _ s at hh
      convert hh.hasDerivWithinAt using 1; ring
    · intro s hs; rw [interior_Icc] at hs
      have ht : 0 < 1-s^2 := by
        nlinarith [mul_pos (sub_pos.mpr hs.2) (show 0 < 1+s by linarith [hs.1])]
      have hsq : (a*s)^2 ≤ s^2 := by
        rw [mul_pow]; apply mul_le_of_le_one_left (sq_nonneg _)
        nlinarith [mul_nonneg (sub_nonneg.mpr (abs_le.mp ha).2)
          (show 0 ≤ 1+a by linarith [(abs_le.mp ha).1])]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
        (div_le_div_of_nonneg_left (by norm_num) ht (by linarith)))
  have heven (s : ℝ) : F (-s) = F s := by simp [F,G, sub_eq_add_neg,add_comm]
  have h := cv.2 (abs_le.mp hx) (show -x ∈ Icc (-1:ℝ) 1 by
    constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2])
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [heven] at h; simp only [smul_eq_mul] at h
  rw [show 1/2*x+1/2*(-x) = 0 by ring, show F 0 = 0 by simp [F,G,klFun_one]] at h
  dsimp only [F,G] at h; linarith

/-- **Quadratic contraction toward a mixture midpoint.** Mix two finite laws in opposite
proportions $t$ and $1-t$. The sum of their KL divergences to the fixed midpoint is at most
$(1-2t)^2$ times the original sum. For Pearson divergence this factor gives equality. At a half-and-half mixture both costs vanish.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §33.2, Proposition 33.7, p. 633, gives the midpoint contraction inequality
for probability laws, for KL and also for chi-square divergence. This proof works for arbitrary
nonnegative finite vectors without normalization and proves exact scaling for the Pearson
generator.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem midpoint_divergence_contraction {A : Type*} [Fintype A] (p q : A → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) {t₀ : ℝ} (ht : t₀ ∈ Set.Icc 0 1) :
    let m := fun x => (p x+q x)/2
    let mix := fun (t : ℝ) x => (1-t)*p x+t*q x
    let J := fun f t => fDiv f (mix t) m + fDiv f (mix (1-t)) m
    J klFun t₀ ≤ (1-2*t₀)^2 * J klFun 0 ∧
      J (fun u => (u-1)^2) t₀ = (1-2*t₀)^2 * J (fun u => (u-1)^2) 0 := by
  intro m mix J
  let a := 1-2*t₀
  have ha : |a| ≤ 1 := abs_le.mpr ⟨by dsimp [a]; linarith [ht.2],by dsimp [a]; linarith [ht.1]⟩
  have repr (f : ℝ → ℝ) (t : ℝ) : J f t = ∑ x, m x *
      (f (1+(1-2*t)*((p x-q x)/(p x+q x))) + f (1-(1-2*t)*((p x-q x)/(p x+q x)))) := by
    dsimp only [J,fDiv]; rw [← sum_add_distrib]; apply sum_congr rfl; intro x _
    by_cases h : p x+q x = 0
    · simp [m,h]
    · have eq (s) : mix s x / m x = 1+(1-2*s)*((p x-q x)/(p x+q x)) := by
        dsimp [mix,m]; field_simp; ring
      rw [eq,eq,show 1+(1-2*(1-t))*((p x-q x)/(p x+q x)) =
        1-(1-2*t)*((p x-q x)/(p x+q x)) by ring, mul_add]
  constructor
  · rw [repr,repr,mul_sum]; apply sum_le_sum; intro x _
    have hx : |(p x-q x)/(p x+q x)| ≤ 1 := by
      by_cases h : p x+q x = 0
      · simp [h]
      · have hpos : 0 < p x+q x := lt_of_le_of_ne (add_nonneg (hp x) (hq x)) (Ne.symm h)
        rw [abs_div,abs_of_pos hpos,div_le_one hpos,abs_le]; constructor <;> linarith [hp x,hq x]
    have hh := mul_le_mul_of_nonneg_left (contrast a _ ha hx) (show 0 ≤ m x by
      exact div_nonneg (add_nonneg (hp x) (hq x)) (by norm_num))
    simpa only [a,mul_zero,sub_zero,one_mul,mul_left_comm] using hh
  · rw [repr,repr,mul_sum]; exact sum_congr rfl fun x _ => by ring

end InformationTheory
