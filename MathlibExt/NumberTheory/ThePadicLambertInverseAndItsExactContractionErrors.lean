/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Tactic

/-! # The inverse of a p-adic exponential product -/
namespace MetaMathlibExt
namespace LambertPadic
open NormedSpace FormalMultilinearSeries Filter
open scoped Topology NNReal ENNReal
variable {p : ℕ} [hp : Fact p.Prime]
private abbrev K (p : ℕ) [Fact p.Prime] :=
  ℚ_[p]

private noncomputable def c (p : ℕ) : ℝ :=
  if p = 2 then 2 else Real.sqrt p

private noncomputable def d (p : ℕ) : ℝ :=
  if p = 2 then 1 / 4 else (p : ℝ)⁻¹

private lemma bounds : 1 < c p ∧ 0 < d p ∧ d p * c p < 1 := by
  have H := hp.out.two_le; by_cases E : p = 2
  · simp [E, c, d]; norm_num
  · have T : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have s : 1 < Real.sqrt (p : ℝ) := by rw [Real.lt_sqrt (by norm_num)]; simpa using T
    simp only [d, c, ite_eq_right E]; refine ⟨s, by positivity, ?_⟩;
    rw [inv_mul_lt_iff₀ (by positivity)];
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ p)]

private lemma fac (n : ℕ) :
    ‖(n.factorial : K p)‖⁻¹ = (p : ℝ) ^ (multiplicity p n.factorial) := by
  rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast n.factorial_ne_zero),
    Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]

private lemma fb (n : ℕ) : ‖((n + 1).factorial : K p)‖⁻¹ ≤ c p ^ n := by
  have h := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (by omega : n + 1 ≠ 0);
  rw [fac]; by_cases E : p = 2
  · subst p; change (2 : ℝ) ^ _ ≤ 2 ^ n; norm_num at h
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · have tw : 2 ≤ p - 1 := by have := hp.out.two_le; omega
    have H := Nat.mul_le_mul_right (multiplicity p (n + 1).factorial) tw;
    have HH : 2 * multiplicity p (n + 1).factorial ≤ n := by omega
    simp only [c, ite_eq_right E]; nth_rw 1 [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ p)];
    rw [← pow_mul]; apply pow_le_pow_right₀ _ HH; simpa [c, E] using (bounds (p := p)).1.le

private lemma mem {x : K p} (X : ‖x‖ ≤ d p) :
    x ∈ Metric.eball 0 (expSeries (K p) (K p)).radius := by
  obtain ⟨C, D, F⟩ := bounds (p := p); let r : ℝ≥0 := ⟨(c p)⁻¹, by positivity⟩
  have B : (r : ℝ≥0∞) ≤ (expSeries (K p) (K p)).radius := by
    apply le_radius_of_bound _ 1; intro n;
    rw [expSeries_eq_ofScalars, ofScalars_norm, norm_inv];
    change ‖(n.factorial : K p)‖⁻¹ * ((c p)⁻¹) ^ n ≤ 1
    rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)];
    cases n with
    | zero => simp
    | succ n => exact (fb n).trans (pow_le_pow_right₀ C.le (by omega))
  apply lt_of_lt_of_le _ B; rw [edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal];
  apply
    (ENNReal.ofReal_lt_ofReal_iff
        (show 0 < (r : ℝ) by change 0 < (c p)⁻¹; exact inv_pos.mpr (by linarith))).mpr;
  change ‖x‖ < (c p)⁻¹; rw [← one_div, lt_div_iff₀ (by linarith : 0 < c p)];
  exact (mul_le_mul_of_nonneg_right X (by linarith)).trans_lt F

private lemma expNorm {x : K p} (X : ‖x‖ ≤ d p) : ‖exp x - 1‖ = ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | nz; · simp
  obtain ⟨C, D, F⟩ := bounds (p := p); let f (n : ℕ) := x ^ n / (n.factorial : K p);
  have S := expSeries_div_hasSum_exp_of_mem_ball (K p) x (mem X);
  have V := S.summable.sum_add_tsum_nat_add 2; rw [S.tsum_eq] at V
  have bound (j : ℕ) : ‖f (j + 2)‖ ≤ ‖x‖ * (d p * c p) := by
    dsimp [f];
    rw [norm_div, norm_pow, div_eq_mul_inv];
    calc
      _ ≤ (‖x‖ * (d p) ^ (j + 1)) * (c p) ^ (j + 1) :=
        mul_le_mul (by rw [pow_succ']; gcongr) (fb (j + 1)) (by positivity) (by positivity)
      _ = ‖x‖ * ((d p * c p) ^ (j + 1)) := by rw [mul_pow]; ring
      _ ≤ _ := by
        gcongr; rw [pow_succ];
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) F.le)
  have B : ‖∑' j, f (j + 2)‖ ≤ ‖x‖ * (d p * c p) :=
    (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le bound)
  have E : exp x - 1 = x + ∑' j, f (j + 2) := by
    simp [Finset.sum_range_succ] at V; dsimp [f];
    linear_combination -V
  have l : ‖∑' j, f (j + 2)‖ < ‖x‖ :=
    B.trans_lt (mul_lt_of_lt_one_right (norm_pos_iff.mpr nz) F);
  rw [E, Padic.add_eq_max_of_ne l.ne', max_eq_left l.le]

private lemma dlt : d p < 1 := by obtain ⟨C, D, F⟩ := bounds (p := p); nlinarith

private lemma unit {x : K p} (X : ‖x‖ ≤ d p) : ‖exp x‖ = 1 := by
  have H : ‖exp x - 1‖ < ‖(1 : K p)‖ := by rw [expNorm X, norm_one]; exact X.trans_lt dlt
  simpa [max_eq_right (show ‖exp x - 1‖ ≤ 1 by simpa using H.le)] using
    Padic.add_eq_max_of_ne H.ne

private lemma exdiff {x y : K p} (X : ‖x‖ ≤ d p) (Y : ‖y‖ ≤ d p) :
    ‖exp x - exp y‖ = ‖x - y‖ := by
  have T : ‖x - y‖ ≤ d p := by
    simpa only [sub_eq_add_neg, norm_neg] using
      (Padic.nonarchimedean x (-y)).trans (max_le X (by simpa using Y))
  have E := exp_add_of_mem_ball (mem T) (mem Y); rw [sub_add_cancel] at E;
  rw [E, ← sub_one_mul, norm_mul, unit Y, mul_one, expNorm T]

private lemma iso {x y : K p} (X : ‖x‖ ≤ d p) (Y : ‖y‖ ≤ d p) :
    ‖x * exp x - y * exp y‖ = ‖x - y‖ := by
  by_cases e : x = y; · simp [e]
  have l : ‖y * (exp x - exp y)‖ < ‖(x - y) * exp x‖ := by
    rw [norm_mul, norm_mul, unit X, mul_one, exdiff X Y];
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr e)) (Y.trans_lt dlt)
  rw [show x * exp x - y * exp y = (x - y) * exp x + y * (exp x - exp y) by ring,
    Padic.add_eq_max_of_ne l.ne', max_eq_left l.le, norm_mul, unit X, mul_one]

private lemma compactSurj {X : Type*} [MetricSpace X] [CompactSpace X] (f : X → X)
    (h : Isometry f) : Function.Surjective f := by
  intro x; change x ∈ Set.range f; rw [← (isCompact_range h.continuous).isClosed.closure_eq];
  apply Metric.mem_closure_iff.mpr; intro ε E
  obtain ⟨a, s, S, T⟩ := CompactSpace.tendsto_subseq (fun n ↦ f^[n] x)
  obtain ⟨m, M⟩ := Metric.cauchySeq_iff.mp T.cauchySeq ε E
  have A := M m le_rfl (m + 1) (by omega); change dist (f^[s m] x) (f^[s (m + 1)] x) < ε at A
  obtain ⟨d, D⟩ := Nat.exists_eq_add_of_lt (S (by omega : m < m + 1)); rw [D] at A
  have I (n : ℕ) : Isometry (f^[n]) := by
    induction n with
    | zero => exact isometry_id
    | succ n ih => exact ih.comp h
  use f^[d + 1] x; refine ⟨⟨f^[d] x, (Function.iterate_succ_apply' ..).symm⟩, ?_⟩
  rw [show s m + d + 1 = s m + (d + 1) by omega, Function.iterate_add_apply,
    (I _).dist_eq] at A;
  exact A

private lemma negsmall {x : K p} (X : ‖x‖ ≤ d p) : ‖-x‖ ≤ d p := by rwa [norm_neg]

private lemma inverse {y : K p} (Y : ‖y‖ ≤ d p) :
    ∃ w : K p,
      ‖w‖ ≤ d p ∧
        w * exp w = y ∧
          (∀ j : ℕ, ‖(fun a : K p ↦ y * exp (-a))^[j] 0 - w‖ = ‖y‖ ^ (j + 1)) ∧
            ∀ v : K p, ‖v‖ ≤ d p → v * exp v = y → v = w := by
  let B := Metric.closedBall (0 : K p) (d p);
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f (z : B) : B :=
    ⟨z.val * exp z.val,
      by
      have H : ‖z.val‖ ≤ d p := by
        simpa only [B, Metric.mem_closedBall, dist_zero_right] using z.prop
      simpa [B, norm_mul, unit H] using H⟩
  have h : Isometry f :=
    Isometry.of_dist_eq fun x z ↦ by
      change dist (x.val * exp x.val) (z.val * exp z.val) = dist x.val z.val;
      rw [dist_eq_norm, dist_eq_norm];
      exact
        iso (by simpa only [B, Metric.mem_closedBall, dist_zero_right] using x.prop)
          (by simpa only [B, Metric.mem_closedBall, dist_zero_right] using z.prop)
  obtain ⟨w, W⟩ := compactSurj f h (⟨y, by simpa [B] using Y⟩ : B);
  have E : w.val * exp w.val = y := congrArg Subtype.val W;
  have ws : ‖w.val‖ ≤ d p := by
    simpa only [B, Metric.mem_closedBall, dist_zero_right] using w.prop
  have nw : ‖w.val‖ = ‖y‖ := by rw [← E, norm_mul, unit ws, mul_one]
  have ep : exp w.val * exp (-w.val) = 1 := by
    rw [← exp_add_of_mem_ball (mem ws) (mem (negsmall ws)), add_neg_cancel, exp_zero]
  have fixed : y * exp (-w.val) = w.val := by rw [← E, mul_assoc, ep, mul_one]
  let g (a : K p) := y * exp (-a);
  have small (n : ℕ) : ‖g^[n] 0‖ ≤ d p := by
    induction n with
    | zero => simpa using (bounds (p := p)).2.1.le
    | succ n ih =>
      rw [Function.iterate_succ_apply']; change ‖y * exp (-(g^[n] 0))‖ ≤ _
      rw [norm_mul, unit (negsmall ih), mul_one]; exact Y
  refine ⟨w.val, ws, E, ?_, ?_⟩
  · intro j; change ‖g^[j] 0 - w.val‖ = _;
    induction j with
    | zero => simpa using nw
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      change ‖y * exp (-(g^[j] 0)) - w.val‖ = _; nth_rw 1 [← fixed];
      rw [← mul_sub, norm_mul, exdiff (negsmall (small _)) (negsmall ws), neg_sub_neg,
        norm_sub_rev, ih];
      ring
  · intro v V eq; have T := iso V ws; rw [eq, E, sub_self, norm_zero] at T;
    exact sub_eq_zero.mp (norm_eq_zero.mp T.symm)

public instance lambertThreePrime : Fact (Nat.Prime 3) := ⟨by decide⟩
private noncomputable abbrev z : K 3 :=
  27723

private lemma zsmall : ‖z‖ ≤ 1 / 3 := by
  rw [show z = (3 : K 3) * ((9241 : ℤ) : K 3) by norm_num, norm_mul,
    show ‖(3 : K 3)‖ = 1 / 3 by simpa [one_div] using Padic.norm_p (p := 3)];
  exact mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one _)

private lemma resid : ‖z * exp z - 3‖ ≤ (1 / 3 : ℝ) ^ 10 := by
  let f (n : ℕ) := z ^ n / (n.factorial : K 3);
  let u : ℚ := (27723 : ℚ) * (∑ n ∈ Finset.range 20, (27723 : ℚ) ^ n / n.factorial) - 3
  have ce :
    u =
      (3 : ℚ) ^ 10 *
        (92873038471361080862264492657572167161130887372265923342751240571144906089759281 /
          9270317056000) :=
    by decide +kernel
  let A : ℤ :=
    92873038471361080862264492657572167161130887372265923342751240571144906089759281;
  let B : ℤ := 9270317056000
  have zn : ‖(3 : K 3)‖ = 1 / 3 := by simpa [one_div] using Padic.norm_p (p := 3)
  have bn : ‖(B : K 3)‖ = 1 :=
    Padic.norm_intCast_eq_one_iff.mpr (Int.isCoprime_iff_gcd_eq_one.mpr (by decide +kernel))
  have xx : z * (∑ n ∈ Finset.range 20, f n) - 3 = (3 : K 3) ^ 10 * ((A : K 3) / B) := by
    change u = 3 ^ 10 * ((A : ℚ) / B) at ce; have T := congrArg (algebraMap ℚ (K 3)) ce;
    dsimp only [u] at T;
    simp only [map_sub, map_mul, map_sum, map_div₀, map_pow, map_natCast, map_intCast,
      map_ofNat] at T;
    exact T
  have sm : ‖z * (∑ n ∈ Finset.range 20, f n) - 3‖ ≤ (1 / 3 : ℝ) ^ 10 := by
    rw [xx, norm_mul, norm_pow, zn, norm_div, bn, div_one];
    exact mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one _)
  have tail (j : ℕ) : ‖f (j + 20)‖ ≤ (1 / 3 : ℝ) ^ 10 := by
    have h := sub_one_mul_multiplicity_factorial_lt_of_ne_zero 3 (by omega : j + 20 ≠ 0);
    change 2 * multiplicity 3 (j + 20).factorial < j + 20 at h;
    let v := multiplicity 3 (j + 20).factorial;
    have q : v + 10 ≤ j + 20 := by dsimp [v]; omega
    dsimp only [f]; rw [norm_div, norm_pow, div_eq_mul_inv, fac];
    calc
      _ ≤ (1 / 3 : ℝ) ^ (v + 10) * 3 ^ v := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact
          (pow_le_pow_left₀ (norm_nonneg z) zsmall (j + 20)).trans
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) q)
      _ = _ := by
        rw [pow_add];
        calc
          _ = ((1 / 3 : ℝ) * 3) ^ v * (1 / 3 : ℝ) ^ 10 := by rw [mul_pow]; ring
          _ = _ := by norm_num
  have S := expSeries_div_hasSum_exp_of_mem_ball (K 3) z (mem (by simpa [d] using zsmall));
  have H := S.summable.sum_add_tsum_nat_add 20; rw [S.tsum_eq] at H
  let t := ∑' j, f (j + 20);
  have T : ‖t‖ ≤ (1 / 3 : ℝ) ^ 10 := (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le tail)
  rw [show z * exp z - 3 = (z * ∑ n ∈ Finset.range 20, f n) - 3 + z * t by
      dsimp [f, t];
      rw [← H]; ring];
  apply (Padic.nonarchimedean ..).trans; apply max_le sm; rw [norm_mul];
  exact (mul_le_of_le_one_left (norm_nonneg _) (zsmall.trans (by norm_num))).trans T

end LambertPadic
open LambertPadic NormedSpace

/-- **The p-adic Lambert inverse and its exact errors.**

Let $p$ be prime and take the disc $D=p\mathbb Z_p$ for odd $p$ or $D=4\mathbb Z_2$ for
$p=2$. The function $x\mapsto x\exp(x)$ is an isometric bijection of $D$ with itself.
Given $y\in D$, let $w$ be its unique preimage. Starting from zero, repeat
$a\mapsto y\exp(-a)$. After $j$ steps the error has norm $|y|_p^{j+1}$, so when $y\ne0$
its valuation is exactly $(j+1)v_p(y)$.

Source: Keith Conrad, [Hensel’s Lemma](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf#page=23),
Example 10.9, gives the formal Lambert inverse. His [Infinite Series in p-adic Fields](https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf#page=15),
§4, gives the exponential estimates. The isometry, inverse on the disc and exact error
are derived here. -/
public theorem padic_lambert_inverse_and_errors (p : ℕ) [Fact p.Prime] :
    let D := {x : ℚ_[p] | ‖x‖ ≤ if p = 2 then (1 / 4 : ℝ) else (p : ℝ)⁻¹}
    (∀ x ∈ D, ∀ y ∈ D, dist (x * exp x) (y * exp y) = dist x y) ∧
      ∀ y ∈ D,
        ∃ w ∈ D,
          w * exp w = y ∧
            (∀ j : ℕ, ‖(fun a : ℚ_[p] ↦ y * exp (-a))^[j] 0 - w‖ = ‖y‖ ^ (j + 1)) ∧
              ∀ v ∈ D, v * exp v = y → v = w :=
  by
  refine ⟨fun x X y Y ↦ ?_, fun _ Y ↦ inverse Y⟩; rw [dist_eq_norm, dist_eq_norm];
  exact iso X Y

/-- **The first ten ternary places of the Lambert inverse at three.**

In the disc $3\mathbb Z_3$, the unique solution of $w\exp(w)=3$ is congruent to 27723
modulo $3^{10}$. The congruence is expressed as a bound for the 3-adic distance.

Source: Keith Conrad, [Hensel’s Lemma](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf#page=23),
Example 10.9, introduces the formal inverse. This residue follows by evaluating the
exponential to finite precision and using the isometry of the exponential product. -/
public theorem ternary_lambert_inverse_at_three :
    ∃ w : ℚ_[3], ‖w‖ ≤ 1 / 3 ∧ w * exp w = 3 ∧ ‖w - 27723‖ ≤ (1 / 3 : ℝ) ^ 10 := by
  have Y : ‖(3 : K 3)‖ ≤ d 3 := by
    rw [show ‖(3 : K 3)‖ = 1 / 3 by simpa [one_div] using Padic.norm_p (p := 3)]; norm_num [d]
  obtain ⟨w, W, E, _⟩ := inverse Y; refine ⟨w, by simpa [d, one_div] using W, E, ?_⟩;
  rw [norm_sub_rev, ← iso (by simpa [d, one_div] using zsmall : ‖z‖ ≤ d 3) W, E]; exact resid

end MetaMathlibExt
