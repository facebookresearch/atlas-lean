/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Finset

private lemma tangent {q r : ℝ} (hq : q < 0) (hr : 0 < r) :
    0 ≤ r ^ q - 1 - q * (r - 1) ∧ (r ^ q - 1 - q * (r - 1) = 0 ↔ r = 1) := by
  by_cases h : r = 1
  · simp [h]
  · have hlog := mul_lt_mul_of_neg_left (log_lt_sub_one_of_pos hr h) hq
    have hex := Real.add_one_le_exp (log r * q)
    rw [← rpow_def_of_pos hr] at hex
    have pos : 0 < r ^ q - 1 - q * (r - 1) := by nlinarith only [hex,hlog]
    exact ⟨pos.le, iff_of_false (ne_of_gt pos) h⟩

/-- **A positive score has a unique minimizing partner at negative conjugate order.**
Let $0<p<1$, let $q=p/(p-1)$, and take positive weights of total mass one on a finite
nonempty set. For $f>0$ write $F=(\sum w_i f_i^p)^{1/p}$. Among $g>0$ normalized by
$\sum w_i g_i^q=1$, the smallest possible pairing $\sum w_i f_i g_i$ is $F$. Its unique
minimizer is $g_i=(f_i/F)^{p-1}$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Reverse Hölder inequality in Exercise 10.6, p. 314, which states a dual
infimum for positive functions on a probability space at p<1. For a finite positive law and
0<p<1, the attaining power tilt and its uniqueness are proved here; no endpoint or reverse-noise
inequality is claimed. -/
theorem reverse_holder_minimizing_tilt {I : Type*} [Fintype I]
    (w f : I → ℝ) (hw : ∀ i, 0 < w i) (hf : ∀ i, 0 < f i) (mass : ∑ i, w i = 1)
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    let F := (∑ i, w i * f i ^ p) ^ (1 / p)
    let q := p / (p - 1)
    let v := fun i => (f i / F) ^ (p - 1)
    (∀ i, 0 < v i) ∧ (∑ i, w i * v i ^ q) = 1 ∧ (∑ i, w i * f i * v i) = F ∧
      ∀ g : I → ℝ, (∀ i, 0 < g i) → (∑ i, w i * g i ^ q) = 1 →
        F ≤ ∑ i, w i * f i * g i ∧ ((∑ i, w i * f i * g i) = F ↔ g = v) := by
  classical
  intro F q v
  have : Nonempty I := by
    by_contra empty; have : IsEmpty I := not_nonempty_iff.mp empty; simp at mass
  let T := ∑ i, w i * f i ^ p
  have tp : 0 < T := sum_pos (fun i _ => mul_pos (hw i) (rpow_pos_of_pos (hf i) _)) univ_nonempty
  have fp : 0 < F := rpow_pos_of_pos tp _
  have powF : F ^ p = T := by
    dsimp only [F]; rw [← rpow_mul tp.le]; simp [hp.ne', T]
  let u := fun i => f i / F
  have up i : 0 < u i := div_pos (hf i) fp
  have vp i : 0 < v i := rpow_pos_of_pos (up i) _
  have hq : q < 0 := div_neg_of_pos_of_neg hp (sub_neg.mpr hp')
  have vq i : v i ^ q = u i ^ p := by
    dsimp [v,q,u]; rw [← rpow_mul (div_nonneg (hf i).le fp.le)]
    congr 1; field_simp [sub_ne_zero.mpr hp'.ne]
  let d := fun i => w i * u i ^ p
  have dp i : 0 < d i := mul_pos (hw i) (rpow_pos_of_pos (up i) _)
  have ds : ∑ i, d i = 1 := by
    dsimp [d,u]; simp_rw [div_rpow (hf _).le fp.le, powF, mul_div_assoc', ← sum_div]
    exact div_self tp.ne'
  have pair i : w i * f i * v i = F * d i := by
    dsimp [v,d,u]; rw [rpow_sub_one (div_ne_zero (hf i).ne' fp.ne')]
    field_simp [(hf i).ne', fp.ne']
  have opt : (∑ i, w i * f i * v i) = F := by simp_rw [pair, ← mul_sum, ds, mul_one]
  refine ⟨vp, by simpa only [vq] using ds, opt, ?_⟩
  intro g hg norm
  let r := fun i => g i / v i
  have rp i : 0 < r i := div_pos (hg i) (vp i)
  have rnorm : (∑ i, d i * r i ^ q) = 1 := by
    rw [← norm]; apply sum_congr rfl; intro i _; dsimp only [d,r]
    rw [div_rpow (hg i).le (vp i).le, ← vq]; field_simp [(rpow_pos_of_pos (vp i) q).ne']
  have rg i : F * (d i * r i) = w i * f i * g i := by
    dsimp only [r]; rw [← mul_assoc, ← pair]; field_simp [(vp i).ne']
  let z := fun i => d i * (r i ^ q - 1 - q * (r i - 1))
  have zn i : 0 ≤ z i := mul_nonneg (dp i).le (tangent hq (rp i)).1
  have zs : (∑ i, z i) = -q * ((∑ i, d i * r i) - 1) := by
    have lin i : z i = d i * r i ^ q - d i - (d i * r i - d i) * q := by dsimp [z]; ring
    simp_rw [lin, sum_sub_distrib, ← sum_mul, sum_sub_distrib, rnorm, ds]; ring
  have one : 1 ≤ ∑ i, d i * r i := by
    have hz := sum_nonneg (s := univ) (fun i _ => zn i)
    rw [zs] at hz; exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (neg_pos.mpr hq)).mp hz)
  have scale : F * (∑ i, d i * r i) = ∑ i, w i * f i * g i := by rw [mul_sum]; simp_rw [rg]
  refine ⟨by nlinarith only [scale,mul_le_mul_of_nonneg_left one fp.le], ?_⟩
  constructor
  · intro eq; have unit : (∑ i, d i * r i) = 1 := by nlinarith only [scale,eq,fp]
    have zero := (sum_eq_zero_iff_of_nonneg fun i _ => zn i).mp (zs.trans (by simp [unit]))
    funext i; have ti := (tangent hq (rp i)).2.mp
      ((mul_eq_zero.mp (zero i (mem_univ i))).resolve_left (dp i).ne')
    exact (div_eq_one_iff_eq (vp i).ne').mp ti
  · rintro rfl; exact opt

end MathlibExt.Complexity
