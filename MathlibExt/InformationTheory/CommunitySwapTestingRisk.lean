/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

public section

noncomputable section

open Finset Real
open scoped BigOperators

namespace InformationTheory

private abbrev EdgePair := Bool × Bool
private abbrev Data (r : ℕ) := Fin r → EdgePair

private def bitMass (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

private def edgeLaw (r : ℕ) (p q : ℝ) (x : Data r) : ℝ :=
  ∏ i, bitMass p (x i).1 * bitMass q (x i).2

private def diff (r : ℕ) (x : Data r) : ℝ :=
  ∑ i, ((if (x i).1 then (1 : ℝ) else 0) - (if (x i).2 then 1 else 0))

private lemma bit_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1) (b : Bool) :
    0 < bitMass p b := by
  cases b <;> simp [bitMass, hp, sub_pos.mpr hp']

private lemma edge_sum (r : ℕ) (p q : ℝ) : (∑ x, edgeLaw r p q x) = 1 := by
  have step : (∑ z : EdgePair, bitMass p z.1 * bitMass q z.2) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, bitMass, Bool.false_eq_true, ↓reduceIte]
    ring
  unfold edgeLaw
  rw [← Fintype.prod_sum (fun (_ : Fin r) (z : EdgePair) => bitMass p z.1 * bitMass q z.2)]
  simp only [step, prod_const_one]

-- Common edges and common nonedges contribute zero to the log likelihood ratio.
private lemma swap_order (r : ℕ) {p q : ℝ} (hq : 0 < q) (hpq : q < p)
    (hp : p < 1) (x : Data r) :
    edgeLaw r q p x ≤ edgeLaw r p q x ↔ 0 ≤ diff r x := by
  let c := (log p - log q) + (log (1 - q) - log (1 - p))
  have hp₀ := hq.trans hpq
  have hq₁ := hpq.trans hp
  have hc : 0 < c := add_pos (sub_pos.mpr (log_lt_log hq hpq))
    (sub_pos.mpr (log_lt_log (sub_pos.mpr hp) (by linarith)))
  have hpz (z : EdgePair) : 0 < bitMass p z.1 * bitMass q z.2 :=
    mul_pos (bit_pos hp₀ hp _) (bit_pos hq hq₁ _)
  have hqz (z : EdgePair) : 0 < bitMass q z.1 * bitMass p z.2 :=
    mul_pos (bit_pos hq hq₁ _) (bit_pos hp₀ hp _)
  have atom (z : EdgePair) :
      log (bitMass p z.1 * bitMass q z.2) - log (bitMass q z.1 * bitMass p z.2) =
        ((if z.1 then (1 : ℝ) else 0) - (if z.2 then 1 else 0)) * c := by
    rw [log_mul (bit_pos hp₀ hp _).ne' (bit_pos hq hq₁ _).ne',
      log_mul (bit_pos hq hq₁ _).ne' (bit_pos hp₀ hp _).ne']
    rcases z with ⟨a,b⟩
    cases a <;> cases b <;> simp [bitMass, c] <;> ring
  have logratio : log (edgeLaw r p q x) - log (edgeLaw r q p x) = diff r x * c := by
    unfold edgeLaw diff
    rw [log_prod (fun i _ => (hpz (x i)).ne'), log_prod (fun i _ => (hqz (x i)).ne'),
      ← sum_sub_distrib, sum_mul]
    exact sum_congr rfl fun i _ => atom (x i)
  have hP : 0 < edgeLaw r p q x := prod_pos fun i _ => hpz (x i)
  have hQ : 0 < edgeLaw r q p x := prod_pos fun i _ => hqz (x i)
  rw [← log_le_log_iff hQ hP, ← sub_nonneg, logratio]
  constructor
  · intro h
    by_contra! hn
    exact (not_lt_of_ge h) (mul_neg_of_neg_of_pos hn hc)
  · intro h
    exact mul_nonneg h hc.le

private lemma tilted_root {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u * exp (-(log (u / v)) / 2) = sqrt (u * v) := by
  have he : exp (-(log (u / v)) / 2) ^ 2 = (u / v)⁻¹ := by
    rw [pow_two, ← exp_add,
      show -(log (u / v)) / 2 + -(log (u / v)) / 2 = -log (u / v) by ring,
      exp_neg, exp_log (div_pos hu hv)]
  apply (sq_eq_sq₀ (mul_pos hu (exp_pos _)).le (sqrt_nonneg _)).1
  rw [mul_pow, he, sq_sqrt (mul_pos hu hv).le]
  field_simp [hu.ne', hv.ne']

-- Jensen uses Bern(p) as the averaging law. Hence only d(p‖q) occurs.
private lemma bern_affinity_lower {p q : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hq : 0 < q) (hq' : q < 1) :
    exp (-(p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))) / 2) ≤
      sqrt (p * q) + sqrt ((1 - p) * (1 - q)) := by
  let x := -log (p / q) / 2
  let y := -log ((1 - p) / (1 - q)) / 2
  have hj := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) hp.le
    (sub_nonneg.mpr hp'.le) (by ring : p + (1 - p) = 1)
  simp only [smul_eq_mul] at hj
  calc
    _ = exp (p * x + (1 - p) * y) := by congr 1; dsimp [x, y]; ring
    _ ≤ p * exp x + (1 - p) * exp y := hj
    _ = _ := by
      rw [show p * exp x = sqrt (p * q) from tilted_root hp hq,
        show (1 - p) * exp y = sqrt ((1 - p) * (1 - q)) from
          tilted_root (sub_pos.mpr hp') (sub_pos.mpr hq')]

private lemma swap_overlap (r : ℕ) {p q : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hq : 0 < q) (hq' : q < 1) :
    let A := sqrt (p * q) + sqrt ((1 - p) * (1 - q))
    A ^ (4 * r) ≤ 2 * ∑ x, min (edgeLaw r p q x) (edgeLaw r q p x) := by
  classical
  intro A
  let u := fun b : Bool => sqrt (bitMass p b * bitMass q b)
  let G := fun x : Data r => ∏ i, u (x i).1 * u (x i).2
  have usq (b : Bool) : u b ^ 2 = bitMass p b * bitMass q b :=
    sq_sqrt (mul_pos (bit_pos hp hp' b) (bit_pos hq hq' b)).le
  have usum : (∑ b, u b) = A := by
    simp [u, A, bitMass]
  have step : (∑ z : EdgePair, u z.1 * u z.2) = A ^ 2 := by
    rw [Fintype.sum_prod_type, ← usum, pow_two, sum_mul_sum]
  have gsum : (∑ x, G x) = (A ^ 2) ^ r := by
    dsimp only [G]
    rw [← Fintype.prod_sum (fun (_ : Fin r) (z : EdgePair) => u z.1 * u z.2)]
    simp only [step, prod_const, card_univ, Fintype.card_fin]
  have gsq (x : Data r) : G x ^ 2 = edgeLaw r p q x * edgeLaw r q p x := by
    dsimp only [G, edgeLaw]
    rw [pow_two, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    calc
      _ = u (x i).1 ^ 2 * u (x i).2 ^ 2 := by ring
      _ = _ := by rw [usq, usq]; ring
  have hP (x : Data r) : 0 ≤ edgeLaw r p q x :=
    prod_nonneg fun i _ => mul_nonneg (bit_pos hp hp' _).le (bit_pos hq hq' _).le
  have hQ (x : Data r) : 0 ≤ edgeLaw r q p x :=
    prod_nonneg fun i _ => mul_nonneg (bit_pos hq hq' _).le (bit_pos hp hp' _).le
  have hCS := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (f := fun x => min (edgeLaw r p q x) (edgeLaw r q p x))
    (g := fun x => max (edgeLaw r p q x) (edgeLaw r q p x)) (r := G)
    (fun x _ => le_min (hP x) (hQ x)) (fun x _ => (hP x).trans (le_max_left _ _))
    (fun x _ => by rw [min_mul_max, gsq])
  have hmax : (∑ x, max (edgeLaw r p q x) (edgeLaw r q p x)) ≤ 2 := by
    calc
      _ ≤ ∑ x, (edgeLaw r p q x + edgeLaw r q p x) := by
        apply sum_le_sum
        exact fun x _ => max_le (le_add_of_nonneg_right (hQ x)) (le_add_of_nonneg_left (hP x))
      _ = 2 := by rw [sum_add_distrib, edge_sum, edge_sum]; norm_num
  have hmin : 0 ≤ ∑ x, min (edgeLaw r p q x) (edgeLaw r q p x) :=
    sum_nonneg fun x _ => le_min (hP x) (hQ x)
  rw [gsum, ← pow_mul, ← pow_mul, show 2 * (r * 2) = 4 * r by omega] at hCS
  linarith only [hCS, mul_le_mul_of_nonneg_left hmax hmin]

/-- **Optimal two-vertex membership test with a revealed community.**

Let $r\ge 0$ and $0<q<p<1$. With $r$ known community members, the two tagged vertices give
$2r$ edge indicators, one pair per member, and all $2r$ indicators are mutually independent
under each hypothesis. Under the first hypothesis the first indicator of every pair has
success probability $p$ and the second has $q$; under the second hypothesis these are
$(q,p)$. With equal priors, the risk of a randomized test $T$ (the probability of deciding for
the first hypothesis, with values in $[0,1]$) is half the sum of its two error probabilities.
The test that decides for the first hypothesis exactly when the first tagged vertex has at
least as many edges as the second (ties go to the first) has risk $R^*$ equal to half the
overlap $\sum_x \min(P_1(x),P_2(x))$ of the two laws, and $R^*$ is at most the risk of every
randomized test. With $A=\sqrt{pq}+\sqrt{(1-p)(1-q)}$ and
$d(p\|q)=p\log(p/q)+(1-p)\log((1-p)/(1-q))$ (natural logarithms),
$$\exp(-2r\,d(p\|q))/4 \le A^{4r}/4 \le R^*.$$

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024, §30.3, Remark 30.4, (30.17), p. 591,
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>. The remark suggests
testing membership of two nodes given the rest. The exact finite test and affinity
and KL bounds are derived here, not the whole-graph almost-exact-recovery reduction. -/
theorem community_swap_testing_risk (r : ℕ) {p q : ℝ}
    (hq : 0 < q) (hpq : q < p) (hp : p < 1) :
    let b := fun (t : ℝ) (z : Bool) => if z then t else 1 - t
    let mass := fun (a c : ℝ) (x : Fin r → Bool × Bool) =>
      ∏ i, b a (x i).1 * b c (x i).2
    let cnt := fun x : Fin r → Bool × Bool =>
      ∑ i, ((if (x i).1 then (1 : ℝ) else 0) - (if (x i).2 then 1 else 0))
    let best := fun x => if 0 ≤ cnt x then (1 : ℝ) else 0
    let risk := fun (T : (Fin r → Bool × Bool) → ℝ) =>
      (∑ x, (mass p q x * (1 - T x) + mass q p x * T x)) / 2
    let A := sqrt (p * q) + sqrt ((1 - p) * (1 - q))
    let D := p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))
    risk best = (∑ x, min (mass p q x) (mass q p x)) / 2 ∧
      exp (-2 * (r : ℝ) * D) / 4 ≤ A ^ (4 * r) / 4 ∧
      A ^ (4 * r) / 4 ≤ risk best ∧
      ∀ T, (∀ x, T x ∈ Set.Icc (0 : ℝ) 1) → risk best ≤ risk T := by
  classical
  intro b mass cnt best risk A D
  have hp₀ := hq.trans hpq
  have hq₁ := hpq.trans hp
  have order (x) : mass q p x ≤ mass p q x ↔ 0 ≤ cnt x :=
    swap_order r hq hpq hp x
  have opt : risk best = (∑ x, min (mass p q x) (mass q p x)) / 2 := by
    apply congrArg (fun t : ℝ => t / 2)
    apply sum_congr rfl
    intro x _
    by_cases h : 0 ≤ cnt x
    · simp [best, h, min_eq_right ((order x).2 h)]
    · have hh : mass p q x ≤ mass q p x := (lt_of_not_ge (mt (order x).1 h)).le
      simp [best, h, min_eq_left hh]
  refine ⟨opt, ?_, ?_, ?_⟩
  · have hbase : exp (-D / 2) ≤ A := bern_affinity_lower hp₀ hp hq hq₁
    have hpow := pow_le_pow_left₀ (exp_pos _).le hbase (4 * r)
    rw [← exp_nat_mul] at hpow
    have hex : ((4 * r : ℕ) : ℝ) * (-D / 2) = -2 * (r : ℝ) * D := by push_cast; ring
    rw [hex] at hpow
    linarith only [hpow]
  · have ha : A ^ (4 * r) ≤ 2 * ∑ x, min (mass p q x) (mass q p x) :=
      swap_overlap r hp₀ hp hq hq₁
    rw [opt]
    linarith only [ha]
  · intro T hT
    rw [opt]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply sum_le_sum
    intro x _
    let m := min (mass p q x) (mass q p x)
    calc
      m = m * (1 - T x) + m * T x := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr (hT x).2))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (hT x).1)

end InformationTheory
