/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

namespace InformationTheory
open Finset Filter
open scoped Topology

/-- **Distinct mean and second-moment stability thresholds under intermittent observation.**
For an unstable scalar predictor started at zero error variance, a perfect observation
resets its conditional error variance to zero. After a missed observation the variance is
multiplied by $g>1$ and increased by one. With independent misses of probability $q>0$, the
first moment is uniformly bounded exactly for $qg<1$, but its second moment requires
$qg^2<1$. Both thresholds are strict: on the unstable side the relevant moment at time $n$
is at least $qn$. The exact transient first moment and an explicit stable second-moment
bound are included.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.2, p. 660 (scalar linear dynamics with innovations).
Proved here: the intermittent-reset moment thresholds and bounds.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem intermittent_prediction_threshold (g q : ℝ) (hg : 1 < g) (hq : q ∈ Set.Ioc 0 1)
    (M S : ℕ → ℝ) (m₀ : M 0 = 0) (s₀ : S 0 = 0)
    (mStep : ∀ n, M (n + 1) = q * (g * M n + 1))
    (sStep : ∀ n, S (n + 1) = q * (g ^ 2 * S n + 2 * g * M n + 1)) :
    (∀ n,M n=q*(∑ j ∈ range n,(q*g)^j)) ∧
      ((∃ B : ℝ,∀ n,M n≤B) ↔ q*g<1) ∧ ((∃ B : ℝ,∀ n,S n≤B) ↔ q*g^2<1) ∧
      (q*g^2<1 → ∀ n,S n≤q*(1+2*g*(q/(1-q*g)))/(1-q*g^2)) ∧
      (1≤q*g → ∀ n,q*n≤M n) ∧ (1≤q*g^2 → ∀ n,q*n≤S n) := by
  have qp := hq.1
  have gp := zero_lt_one.trans hg
  have grow : q*g≤q*g^2 :=
    mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (g-1),hg]) hq.1.le
  have exactM n : M n=q*(∑ j ∈ range n,(q*g)^j) := by
    induction n with
    | zero => simp [m₀]
    | succ n ih => rw [mStep,ih, sum_range_succ']; simp_rw [pow_succ',←mul_sum]; ring
  have mn n : 0≤M n := by
    rw [exactM]; exact mul_nonneg hq.1.le (sum_nonneg fun _ _ => pow_nonneg (mul_pos hq.1 gp).le _)
  have sn n : 0≤S n := by
    induction n with
    | zero => exact s₀.ge
    | succ n ih => rw [sStep]; have h := mn n; positivity
  have boundM (h : q*g<1) n : M n≤q/(1-q*g) := by
    have pos := sub_pos.mpr h
    induction n with
    | zero => rw [m₀]; exact (div_pos hq.1 pos).le
    | succ n ih => rw [mStep]; have e := (le_div_iff₀ pos).mp ih
                   apply (le_div_iff₀ pos).mpr
                   have hmul := mul_le_mul_of_nonneg_left e (mul_pos qp gp).le
                   linarith only [hmul]
  have boundS (h : q*g^2<1) n : S n≤q*(1+2*g*(q/(1-q*g)))/(1-q*g^2) := by
    let b := q/(1-q*g)
    have mb : ∀ n,M n≤b := boundM (grow.trans_lt h)
    have bp : 0≤b := (mn 0).trans (mb 0)
    have den := sub_pos.mpr h
    induction n with
    | zero =>
      rw [s₀]; exact div_nonneg (mul_nonneg hq.1.le (by change 0≤1+2*g*b; positivity)) den.le
    | succ n ih =>
      rw [sStep]; apply (le_div_iff₀ den).mpr; have prev := (le_div_iff₀ den).mp ih
      change _≤q*(1+2*g*b); change _≤q*(1+2*g*b) at prev
      have c := mul_le_mul_of_nonneg_left prev (mul_nonneg hq.1.le (sq_nonneg g))
      have d := mul_le_mul_of_nonneg_left (mb n) (show 0≤2*q*g*(1-q*g^2) by positivity)
      linarith only [c,d]
  have lowM (h : 1≤q*g) n : q*n≤M n := by
    induction n with
    | zero => simp [m₀]
    | succ n ih => rw [mStep]; push_cast; nlinarith only [ih,mul_nonneg (sub_nonneg.mpr h) (mn n)]
  have lowS (h : 1≤q*g^2) n : q*n≤S n := by
    induction n with
    | zero => simp [s₀]
    | succ n ih =>
      rw [sStep]; push_cast; nlinarith only [ih,mul_nonneg (sub_nonneg.mpr h) (sn n),
        mul_nonneg (mul_nonneg hq.1.le gp.le) (mn n)]
  have no (B : ℝ) : ∃ n : ℕ,B<q*n := by
    obtain ⟨n,hn⟩ := exists_nat_gt (B/q)
    exact ⟨n,by have h := (div_lt_iff₀ hq.1).mp hn; linarith only [h]⟩
  refine ⟨exactM,⟨?_,fun h => ⟨_,boundM h⟩⟩,⟨?_,fun h => ⟨_,boundS h⟩⟩,boundS,lowM,lowS⟩
  · rintro ⟨B,h⟩; by_contra! ge; obtain ⟨n,hn⟩ := no B; exact hn.not_ge ((lowM ge n).trans (h n))
  · rintro ⟨B,h⟩; by_contra! ge; obtain ⟨n,hn⟩ := no B; exact hn.not_ge ((lowS ge n).trans (h n))

end InformationTheory
