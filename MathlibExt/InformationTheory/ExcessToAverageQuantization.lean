/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import MathlibExt.InformationTheory.GallagerExponent

namespace InformationTheory

open Finset Real
open MathlibExt.InformationTheory.GallagerExponent (sum_toReal_eq_one)

private lemma restricted_mean {A : Type*} [Fintype A] (S : Finset A) (w z : A → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hz : ∀ x, 0 ≤ z x) {r : ℝ} (hr : 1 ≤ r) :
    (∑ x ∈ S, w x*z x) ≤ (∑ x, w x*z x^r)^(1/r) * (∑ x ∈ S, w x)^(1-1/r) := by
  let e := ∑ x ∈ S, w x
  have hp (x) : 0 ≤ w x*z x^r := mul_nonneg (hw x) (rpow_nonneg (hz x) _)
  rcases (sum_nonneg fun x (_ : x ∈ S) => hw x).eq_or_lt with he | he
  · have h0 (x) (hx : x ∈ S) : w x = 0 :=
      (single_le_sum (fun i _ => hw i) hx).trans he.ge |>.antisymm (hw x)
    rw [sum_eq_zero (fun x hx => by rw [h0 x hx,zero_mul])]
    exact mul_nonneg (rpow_nonneg (sum_nonneg fun x _ => hp x) _) (rpow_nonneg he.le _)
  · change 0 < e at he
    have h := Real.arith_mean_le_rpow_mean S (fun x => w x/e) z
      (fun x _ => div_nonneg (hw x) he.le) (by rw [← sum_div, show ∑ x ∈ S, w x = e from rfl,
        div_self he.ne']) (fun x _ => hz x) hr
    have avg (u : A → ℝ) : (∑ x ∈ S, w x/e * u x) = (∑ x ∈ S, w x*u x)/e := by
      rw [sum_div]; exact sum_congr rfl fun x _ => by ring
    rw [avg,avg,Real.div_rpow (sum_nonneg fun x _ => hp x) he.le,div_le_iff₀ he] at h
    have hb := sum_le_sum_of_subset_of_nonneg (subset_univ S) fun x _ _ => hp x
    change _ ≤ _ * e^(1-1/r)
    rw [rpow_sub he, rpow_one]; apply h.trans
    calc _ = (∑ x ∈ S, w x*z x^r)^(1/r) * (e/e^(1/r)) := by ring
         _ ≤ _ := by gcongr; exact sum_nonneg fun x _ => hp x

/-- **From excess distortion to mean distortion.** A finite source code with nonnegative
distortion misses distortion target $D$ with probability at most $\epsilon \le 1$. If, for some
$r \ge 1$, the distortion to a fallback reproduction has $r$-moment norm $L$, one more
reproduction label suffices to obtain mean distortion at most $D(1-\epsilon)+L\epsilon^{1-1/r}$.
The allowed failure probability can exceed the actual one.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Theorem 24.9, (24.11), pp. 488–489, finite-source version.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem excess_to_average_quantization {A Y : Type*} [Fintype A] {M : ℕ} (p : PMF A)
    (f : A → Fin M) (g : Fin M → Y) (d : A → Y → ℝ) (hd : ∀ x y, 0 ≤ d x y)
    (y₀ : Y) {D ε r : ℝ} (hε : ε ≤ 1) (hr : 1 ≤ r)
    (hfail : (∑ x, if D < d x (g (f x)) then (p x).toReal else 0) ≤ ε) :
    ∃ en : A → Fin (M+1), ∃ de : Fin (M+1) → Y, (∑ x, (p x).toReal * d x (de (en x))) ≤
      D*(1-ε) + (∑ x, (p x).toReal * (d x y₀)^r)^(1/r) * ε^(1-1/r) := by
  classical
  let w := fun x => (p x).toReal
  let z := fun x => d x y₀
  let S := univ.filter fun x => D < d x (g (f x))
  let e := ∑ x ∈ S, w x
  let C := (∑ x, w x * z x^r)^(1/r)
  let F := fun b : ℝ => D*(1-b) + C*b^(1-1/r)
  have hw (x) : 0 ≤ w x := ENNReal.toReal_nonneg
  have hz x : 0 ≤ z x := hd x y₀
  have hc : 0 ≤ C :=
    rpow_nonneg (sum_nonneg fun x _ => mul_nonneg (hw x) (rpow_nonneg (hz x) _)) _
  have e0 : 0 ≤ e := sum_nonneg fun x _ => hw x
  have eε : e ≤ ε := by simpa only [e,S,sum_filter,w] using hfail
  have htotal : ∑ x, w x = 1 := sum_toReal_eq_one _
  have r0 : 0 < r := by linarith
  have hpow := Real.concaveOn_rpow (p := 1-1/r) (by rw [sub_nonneg, div_le_one r0]; exact hr)
    (by linarith [one_div_pos.mpr r0])
  have cf : ConcaveOn ℝ (Set.Ici 0) F := by
    refine ⟨convex_Ici _, ?_⟩
    intro a ha b hb u v hu hv huv
    have hh := hpow.2 ha hb hu hv huv
    simp only [smul_eq_mul] at hh ⊢; dsimp only [F]
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hh), congrArg (fun t : ℝ => D*t) huv]
  have low := cf.min_le_of_mem_Icc e0 (show (0:ℝ) ≤ 1 by norm_num)
    (show ε ∈ Set.Icc e 1 from ⟨eε,hε⟩)
  have F1 : F 1 = C := by simp [F]
  have constCost : (∑ x, w x*z x) ≤ C := Real.arith_mean_le_rpow_mean univ w z
    (fun x _ => hw x) htotal (fun x _ => hz x) hr
  by_cases hn : C ≤ F e
  · rw [F1, min_eq_right hn] at low
    exact ⟨fun _ => Fin.last M, fun _ => y₀, constCost.trans low⟩
  · rw [F1, min_eq_left (le_of_not_ge hn)] at low
    let en := fun x => if x ∈ S then Fin.last M else (f x).castSucc
    let de : Fin (M+1) → Y := Fin.lastCases y₀ g
    refine ⟨en,de,le_trans ?_ low⟩
    change (∑ x, w x * d x (de (en x))) ≤ F e
    rw [← sum_filter_add_sum_filter_not univ (fun x => D < d x (g (f x)))]
    let G := univ.filter fun x => ¬D < d x (g (f x))
    have hg : (∑ x ∈ G, w x) = 1-e := by
      have H := sum_filter_add_sum_filter_not univ (fun x => D < d x (g (f x))) w
      change e + (∑ x ∈ G, w x) = _ at H; linarith
    have L : (∑ x ∈ S, w x * d x (de (en x))) = ∑ x ∈ S, w x * z x :=
      sum_congr rfl fun x hx => by simp [en,de,hx,z]
    have R : (∑ x ∈ G, w x * d x (de (en x))) ≤ (1-e)*D := by
      rw [← hg, sum_mul]; apply sum_le_sum; intro x hx
      have h := (mem_filter.mp hx).2
      have hx' : x ∉ S := fun hs => h (mem_filter.mp hs).2
      simpa [de,en,hx'] using mul_le_mul_of_nonneg_left (le_of_not_gt h) (hw x)
    change (∑ x ∈ S, _) + (∑ x ∈ G, _) ≤ _; rw [L]
    have H := restricted_mean S w z hw hz hr
    change _ ≤ C*e^(1-1/r) at H
    dsimp only [F]; linarith

end InformationTheory
