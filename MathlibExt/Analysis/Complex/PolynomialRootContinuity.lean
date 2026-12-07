/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Multiset.Filter

import Mathlib.Analysis.Analytic.Polynomial
import MathlibExt.Analysis.Complex.RoucheCurve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuity of complex polynomial roots

A single coefficient tolerance works on the finitely many root circles. Rouché's theorem
then preserves the zero counts, and the split factorization identifies analytic orders
with polynomial root multiplicities.
-/

@[expose] public section

namespace MathlibExt.Analysis.RootsContinuityWanted

open Polynomial
open scoped ENat
open Classical

namespace PolynomialRootContinuity

private theorem analytic_eval (p : ℂ[X]) (z : ℂ) : AnalyticAt ℂ p.eval z := by
  have hA : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
  simpa [coe_aeval_eq_eval] using hA.aeval_polynomial p

private theorem order_linear (a z : ℂ) :
    analyticOrderAt (fun w : ℂ => w - a) z = ((if z = a then 1 else 0 : ℕ) : ℕ∞) := by
  by_cases h : z = a
  · subst z
    simp [analyticOrderAt_id_sub_const_self]
  · have hA : AnalyticAt ℂ (fun w : ℂ => w - a) z := analyticAt_id.fun_sub analyticAt_const
    simpa only [if_neg h, Nat.cast_zero] using hA.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr h)

-- Work with the split factorization to identify both notions of order with the same count.
private theorem split_factor_orders (a : ℂ) (ha : a ≠ 0) (s : Multiset ℂ) (z : ℂ) :
    let p := C a * (s.map fun b => X - C b).prod
    p ≠ 0 ∧ analyticOrderAt p.eval z = (s.count z : ℕ∞) ∧ p.rootMultiplicity z = s.count z := by
  classical
  induction s using Multiset.induction_on with
  | empty =>
    have hA : AnalyticAt ℂ (fun _ : ℂ => a) z := analyticAt_const
    have hord := hA.analyticOrderAt_eq_zero.mpr ha
    simpa [ha] using (show C a ≠ 0 ∧
      analyticOrderAt (fun _ : ℂ => a) z = 0 ∧ (C a : ℂ[X]).rootMultiplicity z = 0 from
      ⟨by simp [ha], hord, by simp⟩)
  | cons b s ih =>
    let q : ℂ[X] := C a * (s.map fun c => X - C c).prod
    obtain ⟨hq, hqo, hqm⟩ := ih
    change q ≠ 0 at hq
    change analyticOrderAt q.eval z = (s.count z : ℕ∞) at hqo
    change q.rootMultiplicity z = s.count z at hqm
    have hm : C a * ((b ::ₘ s).map fun c => X - C c).prod = (X - C b) * q := by
      simp only [Multiset.map_cons, Multiset.prod_cons, q]
      ac_rfl
    dsimp only
    rw [hm]
    refine ⟨mul_ne_zero (X_sub_C_ne_zero _) hq, ?_, ?_⟩
    · have hA : AnalyticAt ℂ (fun w : ℂ => w - b) z := analyticAt_id.fun_sub analyticAt_const
      have hev : ((X - C b) * q).eval = (fun w : ℂ => w - b) * q.eval := by
        funext w
        simp only [eval_mul, eval_sub, eval_X, eval_C, Pi.mul_apply]
      rw [hev, analyticOrderAt_mul hA (analytic_eval q z), order_linear, hqo]
      by_cases h : z = b
      · subst z
        simp [Multiset.count_cons, Nat.cast_add, add_comm]
      · simp [Multiset.count_cons, h, Ne.symm h]
    · rw [rootMultiplicity_mul, rootMultiplicity_X_sub_C, hqm]
      · by_cases h : z = b
        · subst z
          simp [Multiset.count_cons, Nat.add_comm]
        · simp [Multiset.count_cons, h, Ne.symm h]
      · exact mul_ne_zero (X_sub_C_ne_zero _) hq

private theorem eval_orders {p : ℂ[X]} (hp : p ≠ 0) (z : ℂ) :
    analyticOrderAt p.eval z = (p.roots.count z : ℕ∞) ∧
      p.rootMultiplicity z = p.roots.count z := by
  classical
  have hcard := (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  have hfactor := (C_leadingCoeff_mul_prod_multiset_X_sub_C hcard).symm
  have h := (split_factor_orders p.leadingCoeff (leadingCoeff_ne_zero.mpr hp) p.roots z).2
  change analyticOrderAt (C p.leadingCoeff * (p.roots.map fun a => X - C a).prod).eval z =
      (p.roots.count z : ℕ∞) ∧
    (C p.leadingCoeff * (p.roots.map fun a => X - C a).prod).rootMultiplicity z = p.roots.count z at h
  have ho := congrArg (fun q : ℂ[X] => analyticOrderAt q.eval z) hfactor
  have hm := congrArg (fun q : ℂ[X] => q.rootMultiplicity z) hfactor
  exact ⟨ho.trans h.1, hm.trans h.2⟩

private theorem analyticOrderNatAt_eval_eq_count {p : ℂ[X]} (hp : p ≠ 0) (z : ℂ) :
    analyticOrderNatAt p.eval z = p.roots.count z := by
  rw [analyticOrderNatAt, (eval_orders hp z).1] <;> simp

private theorem card_filter_eq_sum_count (Q : ℂ → Prop) [DecidablePred Q]
    (s : Multiset ℂ) (t : Finset ℂ) (hst : ∀ z ∈ s, z ∈ t) :
    (s.filter Q).card = ∑ z ∈ t, if Q z then s.count z else 0 := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hat : a ∈ t := hst a (by simp)
    have hs : ∀ z ∈ s, z ∈ t := fun z hz => hst z (by simp [hz])
    have hsplit (z : ℂ) :
        (if Q z then (a ::ₘ s).count z else 0) =
          (if Q z then s.count z else 0) + (if z = a then (if Q a then 1 else 0) else 0) := by
      by_cases hz : z = a
      · subst z
        by_cases hq : Q a <;> simp [Multiset.count_cons, hq, Nat.add_comm]
      · simp [Multiset.count_cons, hz, Ne.symm hz]
    have hone : (∑ z ∈ t, if z = a then (if Q a then (1 : ℕ) else 0) else 0) =
        if Q a then 1 else 0 := by
      calc
        _ = (if a = a then (if Q a then (1 : ℕ) else 0) else 0) :=
          Finset.sum_eq_single a (fun z _ hz => by simp [hz]) (fun h => (h hat).elim)
        _ = _ := by simp
    rw [Finset.sum_congr rfl (fun z _ => hsplit z), Finset.sum_add_distrib, ← ih hs, hone]
    by_cases hq : Q a
    · rw [Multiset.filter_cons_of_pos s hq]
      simp [hq]
    · rw [Multiset.filter_cons_of_neg s hq]
      simp [hq]

private theorem count_openBall {p : ℂ[X]} (hp : p ≠ 0) (z : ℂ) (ε : ℝ) :
    (∑ᶠ w ∈ Metric.ball z ε, analyticOrderNatAt p.eval w) =
      (p.roots.filter fun w => ‖w - z‖ < ε).card := by
  classical
  rw [finsum_mem_def, card_filter_eq_sum_count _ p.roots p.roots.toFinset
    (fun _ hw => Multiset.mem_toFinset.mpr hw)]
  have hsupp : Function.support ((Metric.ball z ε).indicator (analyticOrderNatAt p.eval)) ⊆
      (↑p.roots.toFinset : Set ℂ) := by
    intro w hw
    by_contra hn
    apply hw
    have hn' : w ∉ p.roots := fun h => hn (Multiset.mem_toFinset.mpr h)
    by_cases hb : w ∈ Metric.ball z ε
    · rw [Set.indicator_of_mem hb, analyticOrderNatAt_eval_eq_count hp,
        Multiset.count_eq_zero.mpr hn']
    · exact Set.indicator_of_notMem hb _
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [Set.indicator, Metric.mem_ball, dist_eq_norm, analyticOrderNatAt_eval_eq_count hp]

private theorem center_count {p : ℂ[X]} (hp : p ≠ 0) {z : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hisol : ∀ w ∈ p.roots, w ≠ z → ε ≤ ‖w - z‖) :
    (∑ᶠ w ∈ Metric.ball z ε, analyticOrderNatAt p.eval w) = p.rootMultiplicity z := by
  classical
  have hsingle (w : ℂ) (hw : w ≠ z) :
      (Metric.ball z ε).indicator (analyticOrderNatAt p.eval) w = 0 := by
    by_cases hb : w ∈ Metric.ball z ε
    · rw [Set.indicator_of_mem hb, analyticOrderNatAt_eval_eq_count hp]
      apply Multiset.count_eq_zero.mpr
      intro hr
      exact (not_lt_of_ge (hisol w hr hw))
        (by simpa only [Metric.mem_ball, dist_eq_norm] using hb)
    · exact Set.indicator_of_notMem hb _
  rw [finsum_mem_def, finsum_eq_single _ z hsingle, Set.indicator_of_mem (Metric.mem_ball_self hε),
    analyticOrderNatAt_eval_eq_count hp, (eval_orders hp z).2]

private theorem eval_sub_bound (f g : ℂ[X]) {n : ℕ} (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
    {δ M : ℝ} (hδ : 0 ≤ δ) {w : ℂ} (hw : ‖w‖ ≤ M)
    (hc : ∀ i ≤ n, ‖g.coeff i - f.coeff i‖ < δ) :
    ‖f.eval w - g.eval w‖ ≤ δ * ∑ i ∈ Finset.range (n + 1), M ^ i := by
  have hd := (natDegree_sub_le f g).trans (max_le hf hg)
  rw [← eval_sub, eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow, coeff_sub, norm_sub_rev]
  exact mul_le_mul (hc i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).le
    (pow_le_pow_left₀ (norm_nonneg _) hw _) (pow_nonneg (norm_nonneg _) _) hδ

end PolynomialRootContinuity

open PolynomialRootContinuity in
/-- Roots of a complex polynomial of degree `n ≥ 1` depend continuously on its coefficients:
for every positive radius `ε` at most half the distance between any two distinct roots, there
is a positive coefficient tolerance `δ` such that every degree-`n` polynomial whose coefficients
of indices `0, …, n` differ by less than `δ` has exactly the original root's multiplicity in
each open disc of radius `ε` about a root of the original polynomial.

The roots are quantified directly through `f.roots`, and their multiplicities are given by
`Polynomial.rootMultiplicity`. The pairwise separation condition is vacuous when there is only
one distinct root. Filtering the multiset `g.roots` preserves multiplicities.

Source: M. B. Nathanson and D. A. Ross, *Continuity of the roots of a polynomial*,
Comm. Algebra 52 (2024), no. 6, 2509–2518, Section 1 and Theorems 3 and 6 as numbered in
arXiv:2206.13013v3, https://doi.org/10.1080/00927872.2023.2301540. -/
public theorem exists_pos_delta_roots_disc_card
    (f : Polynomial ℂ) (n : ℕ) (hf : f.natDegree = n) (hn : 1 ≤ n)
    (ε : ℝ) (hε : 0 < ε)
    (hsep : ∀ z ∈ f.roots, ∀ w ∈ f.roots, z ≠ w → ε ≤ ‖z - w‖ / 2) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ g : Polynomial ℂ, g.natDegree = n →
        (∀ i : ℕ, i ≤ n → ‖g.coeff i - f.coeff i‖ < δ) →
        ∀ z ∈ f.roots,
          (g.roots.filter fun w => ‖w - z‖ < ε).card = Polynomial.rootMultiplicity z f := by
  classical
  have hf0 : f ≠ 0 := by intro h; simp [h] at hf; omega
  have hroots : f.roots.toFinset.Nonempty := by
    have hcard : f.roots.card = n := (IsAlgClosed.splits f).natDegree_eq_card_roots.symm.trans hf
    by_contra h
    have hnil : f.roots = 0 := by
      by_contra hne
      obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hne
      exact h ⟨z, Multiset.mem_toFinset.mpr hz⟩
    simp [hnil] at hcard
    omega
  let K : Set ℂ := ⋃ z ∈ f.roots.toFinset, Metric.sphere z ε
  have hK : IsCompact K := by
    dsimp only [K]
    exact f.roots.toFinset.isCompact_biUnion fun z _ => isCompact_sphere z ε
  have sphere_subset {z : ℂ} (hz : z ∈ f.roots) : Metric.sphere z ε ⊆ K := by
    intro w hw
    exact Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨Multiset.mem_toFinset.mpr hz, hw⟩⟩
  obtain ⟨z₀, hz₀⟩ := hroots
  obtain ⟨w₀, hw₀⟩ := (NormedSpace.sphere_nonempty (x := z₀)).mpr hε.le
  have hKne : K.Nonempty := ⟨w₀, sphere_subset (Multiset.mem_toFinset.mp hz₀) hw₀⟩
  have hsep' (z : ℂ) (hz : z ∈ f.roots) (w : ℂ) (hw : w ∈ f.roots) (hne : w ≠ z) :
      2 * ε ≤ ‖w - z‖ := by linarith [hsep w hw z hz hne]
  have hnz (w : ℂ) (hw : w ∈ K) : f.eval w ≠ 0 := by
    intro hzero
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hw
    obtain ⟨hz, hs⟩ := Set.mem_iUnion.mp hz
    have hd : ‖w - z‖ = ε := by simpa only [Metric.mem_sphere, dist_eq_norm] using hs
    have hne : w ≠ z := by
      rintro rfl
      simp only [sub_self, norm_zero] at hd
      linarith
    linarith [hsep' z (Multiset.mem_toFinset.mp hz) w ((mem_roots hf0).mpr hzero) hne]
  have hfcont : Continuous f.eval :=
    continuous_iff_continuousAt.mpr fun w => (analytic_eval f w).continuousAt
  obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn hKne hfcont.norm.continuousOn
  obtain ⟨v, _, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  let m := ‖f.eval u‖
  let M := 1 + ‖v‖
  let B := 1 + ∑ i ∈ Finset.range (n + 1), M ^ i
  have hm : 0 < m := norm_pos_iff.mpr (hnz u hu)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hsum : 0 ≤ ∑ i ∈ Finset.range (n + 1), M ^ i :=
    Finset.sum_nonneg fun i _ => pow_nonneg hM i
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one hsum
  let δ := m / (2 * B)
  have hδ : 0 < δ := div_pos hm (mul_pos two_pos hB)
  have hδB : δ * B = m / 2 := by
    dsimp only [δ]
    field_simp [hB.ne'] <;> ring
  refine ⟨δ, hδ, fun g hg hcoeff z hz => ?_⟩
  have hg0 : g ≠ 0 := by intro h; simp [h] at hg; omega
  have hbound (w : ℂ) (hw : w ∈ Metric.sphere z ε) : ‖f.eval w - g.eval w‖ < ‖f.eval w‖ := by
    have hwK := sphere_subset hz hw
    have hnorm : ‖w‖ ≤ M := (hmax hwK).trans (by dsimp [M]; linarith)
    calc
      ‖f.eval w - g.eval w‖ ≤ δ * ∑ i ∈ Finset.range (n + 1), M ^ i :=
        eval_sub_bound f g hf.le hg.le hδ.le hnorm hcoeff
      _ ≤ δ * B := mul_le_mul_of_nonneg_left (by dsimp only [B]; linarith) hδ.le
      _ = m / 2 := hδB
      _ < m := by linarith
      _ ≤ ‖f.eval w‖ := hmin hwK
  have he := (Complex.rouche_of_isBounded (U := Metric.ball z ε) (f := f.eval) (g := g.eval)
    Metric.isOpen_ball Metric.isBounded_ball (fun w _ => analytic_eval f w)
    (fun w _ => analytic_eval g w) (fun w hw => hbound w (Metric.frontier_ball_subset_sphere hw))).2.2
  rw [count_openBall hg0, center_count hf0 hε
    (fun w hw hne => by linarith [hsep' z hz w hw hne])] at he
  exact he.symm

end MathlibExt.Analysis.RootsContinuityWanted
