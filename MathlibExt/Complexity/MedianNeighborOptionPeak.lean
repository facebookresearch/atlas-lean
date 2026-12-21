/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set MeasureTheory Real

/-- **A tail integral that peaks at the center for $k=1$ and $k=2$.**
For $k\ge1$ and $0<m<1$ write $l=\min(m,1-m)$, $h=1-l$, $r=k/2$, $a=(l/h)^2$ and
$I(a)=\int_0^1 u^r\bigl(1-(1-a+au)^r\bigr)\,du$. Then $l^2 I(a)/2$ is at most
$r/(8(r+1)(2r+1))$, with equality exactly at $m=1/2$; that bound is at most $1/48$; and
$l^2 I(a)/2=1/48$ exactly when $m=1/2$ and $k\in\{1,2\}$.

Motivation, not formalized here: draw $2k+1$ independent uniform observations, condition on
the median $m$, and replace the minimum or the maximum by a fresh uniform draw to maximize the
expected absolute change of the median. Read probabilistically, $l^2 I(a)/2$ is the extra
value of knowing the median's two neighbors before choosing; the theorem proves the analytic
statement, not this model.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite trials, as used in
the grid comparison. The continuous comparison and its sharp bound are local. -/
theorem median_neighbor_option_peak (k : ℕ) (pk : 0 < k) (m : ℝ) (hm : m ∈ Ioo (0 : ℝ) 1) :
    let r := (k:ℝ)/2
    let l := min m (1-m); let h := 1-l; let a := (l/h)^2
    let I := fun a : ℝ => ∫ u in (0:ℝ)..1, u^r*(1-(1-a+a*u)^r)
    let value := l^2/2*I a; let center := r/(8*(r+1)*(2*r+1))
    value≤center ∧ (value=center ↔ m=1/2) ∧ center≤1/48 ∧
      (value=1/48 ↔ m=1/2 ∧ (k=1 ∨ k=2)) := by
  intro r l h a I value center
  have pr : 0<r := by dsimp only [r]; positivity
  have pl : 0<l := lt_min hm.1 (sub_pos.mpr hm.2)
  have ll : l≤1/2 := by
    dsimp only [l]; rcases le_total m (1-m) with v|v
    · rw [min_eq_left v]; linarith
    · rw [min_eq_right v]; linarith
  have ph : 0<h := by dsimp only [h]; linarith only [ll]
  have lr : l≤h := by dsimp only [h]; linarith only [ll]
  have eqc : l=1/2 ↔ m=1/2 := by
    dsimp only [l]; constructor
    · intro e; rcases le_total m (1-m) with t|t
      · rwa [min_eq_left t] at e
      · rw [min_eq_right t] at e; linarith only [e]
    · rintro rfl; norm_num
  have a0 : 0≤a := sq_nonneg _
  have a1 : a≤1 := by
    dsimp only [a]; exact pow_le_one₀ (div_nonneg pl.le ph.le) ((div_le_one ph).mpr lr)
  have cont (t : ℝ) : Continuous (fun u : ℝ => u^r*(1-(1-t+t*u)^r)) := by
    apply Continuous.mul (continuous_rpow_const pr.le)
    exact continuous_const.sub ((continuous_rpow_const pr.le).comp
      (continuous_const.add (continuous_const.mul continuous_id)))
  have integral (t : ℝ) (ht : 0≤t) : (∫ u in (0:ℝ)..1,u^t)=1/(t+1) := by
    rw [integral_rpow (Or.inl (by linarith only [ht]))]
    simp [zero_rpow (by linarith only [ht] : t+1≠0)]
  have eval : I 1=1/(r+1)-1/(2*r+1) := by
    dsimp only [I]; simp only [sub_self,zero_add,one_mul,mul_sub,mul_one]
    rw [intervalIntegral.integral_congr (g:=fun u : ℝ => u^r-u^(2*r))]
    · rw [intervalIntegral.integral_sub ((continuous_rpow_const pr.le).intervalIntegrable _ _)
        ((continuous_rpow_const (by positivity : 0≤2*r)).intervalIntegrable _ _),
        integral _ pr.le,integral _ (by positivity)]
    · intro u hu; rw [uIcc_of_le zero_le_one] at hu; dsimp only
      rcases eq_or_lt_of_le hu.1 with z|p
      · subst u; simp [zero_rpow pr.ne',zero_rpow (by positivity : 0<2*r).ne']
      · rw [← rpow_add p, two_mul]
  have ip : 0<I 1 := by
    rw [eval]; apply sub_pos.mpr; apply one_div_lt_one_div_of_lt (by positivity); linarith
  have up : I a≤I 1 := by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((cont a).intervalIntegrable _ _) ((cont 1).intervalIntegrable _ _)
    intro u hu; simp only [sub_self,zero_add,one_mul]
    apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hu.1 _); apply sub_le_sub_left
    exact rpow_le_rpow hu.1
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr hu.2)]) pr.le
  have ref : (1/8:ℝ)*I 1=center := by rw [eval]; dsimp only [center]; field_simp; ring
  have guard : value≤center := by
    rw [←ref]; apply (mul_le_mul_of_nonneg_left up (by positivity : 0≤l^2/2)).trans
    apply mul_le_mul_of_nonneg_right _ ip.le; nlinarith only [pow_le_pow_left₀ pl.le ll 2]
  have sharp : value=center ↔ m=1/2 := by
    constructor
    · intro e; apply eqc.mp; by_contra! ne; have lt := lt_of_le_of_ne ll ne
      have strict : l^2/2*I 1 < (1/8:ℝ)*I 1 :=
        mul_lt_mul_of_pos_right (by nlinarith only [pow_lt_pow_left₀ lt pl.le (by decide : 2≠0)]) ip
      have before := mul_le_mul_of_nonneg_left up (by positivity : 0≤l^2/2)
      change l^2/2*I a=center at e; linarith only [before,e,strict,ref]
    · intro eq; have e := eqc.mpr eq; have z : a=1 := by dsimp only [a,h]; rw [e]; norm_num
      dsimp only [value]; rw [z,e]; norm_num; linarith only [ref]
  have den : 0<8*(r+1)*(2*r+1) := by positivity
  have gap : (1/48-center)*(48*(r+1)*(2*r+1))=(2*r-1)*(r-1) := by
    dsimp only [center]; field_simp; ring
  have bound : center≤1/48 ∧ (center=1/48 ↔ k=1 ∨ k=2) := by
    by_cases one : k=1
    · subst k; norm_num [center,r]
    by_cases two : k=2
    · subst k; norm_num [center,r]
    have big : 2<(k:ℝ) := by exact_mod_cast (show 2<k by omega)
    have high : 1<r := by dsimp only [r]; linarith only [big]
    have strict : center<1/48 := by
      apply sub_pos.mp; apply pos_of_mul_pos_left (b:=48*(r+1)*(2*r+1)) _ (by positivity)
      rw [gap]; exact mul_pos (by linarith only [high]) (sub_pos.mpr high)
    exact ⟨strict.le,iff_of_false strict.ne (not_or.mpr ⟨one,two⟩)⟩
  exact ⟨guard,sharp,bound.1,⟨fun h => ⟨sharp.mp (le_antisymm guard (h ▸ bound.1)),
    bound.2.mp (le_antisymm bound.1 (h ▸ guard))⟩,fun ⟨h,k⟩ => (sharp.mpr h).trans (bound.2.mpr k)⟩⟩

end MathlibExt.Probability
