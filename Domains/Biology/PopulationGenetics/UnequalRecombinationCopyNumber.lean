/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Neutral copy-number distribution under unequal recombination

A chromosome carries `y ≥ 1` tandem copies of a gene, and `p y` is the frequency of the chromosomes
with `y` copies in an infinite population. Each generation a pair of chromosomes with `m` and `n`
copies is drawn at random. With probability `1 - r` one of them is transmitted unchanged; with
probability `r` unequal recombination marks a uniformly random copy on each and fuses the head of
one with the tail of the other, so that the offspring has `B₁ + B₂ - 1` copies, with `B₁` and `B₂`
independent and uniform on `{1, …, m}` and `{1, …, n}`. Its law is the trapezoidal kernel
`trapezoid m n`, and `step r p` is the frequency distribution in the next generation.

## Main results

* `neutral_copyNumber_distribution`: the recursion keeps the mean copy number, the discrete Gamma
  kernel `statDist a` of shape `2` is stationary for every recombination probability, its mean
  `coth (a / 2)` determines `a`, and the diploid copy number has a discrete Gamma kernel of shape
  `4`.

## References

* M. Otto, Y. Zheng, T. Wiehe, *Recombination, selection, and the evolution of tandem gene arrays*,
  Genetics 221(3) (2022) iyac052, <https://doi.org/10.1093/genetics/iyac052>: Methods, "Model";
  Results, "y-only model", equations (4) and (5) and Proposition 1; Appendix, proof of
  Proposition 1.
-/

@[expose] public section

open Finset

namespace Domains.Biology.PopulationGenetics.UnequalRecombinationCopyNumber

/-- **Trapezoidal recombination kernel.** For natural numbers `m`, `n` and `y`, `trapezoid m n y`
is the number of pairs `(b₁, b₂)` with `1 ≤ b₁ ≤ m`, `1 ≤ b₂ ≤ n` and `b₁ + b₂ - 1 = y`, divided
by `m n` and read as `0` when `m n = 0`: for `m, n ≥ 1`, the probability that `B₁ + B₂ - 1 = y`
when `B₁` and `B₂` are independent and uniform on `{1, …, m}` and `{1, …, n}`. -/
noncomputable def trapezoid (m n y : ℕ) : ℝ :=
  (#{b ∈ Icc 1 m ×ˢ Icc 1 n | b.1 + b.2 - 1 = y} : ℝ) / (m * n)

/-- **Neutral recursion of copy-number frequencies under unequal recombination.** For a
recombination probability `r` and frequencies `p y` of the chromosomes with `y` copies,
`step r p y` is the frequency of the chromosomes with `y` copies in the next generation,

`step r p y = (1 - r) p y + r ∑ (y₁, y₂), p y₁ p y₂ T(y; y₁, y₂)`,

with `T(y; y₁, y₂) = trapezoid y₁ y₂ y` and the sum over all pairs of natural numbers, read as `0`
when it does not converge. -/
noncomputable def step (r : ℝ) (p : ℕ → ℝ) (y : ℕ) : ℝ :=
  (1 - r) * p y + r * ∑' q : ℕ × ℕ, p q.1 * p q.2 * trapezoid q.1 q.2 y

/-- **Discrete Gamma kernel of shape 2.** For `a : ℝ` and a natural number `y`,

`statDist a y = (e^a - 1)² / e^a · y e^(-a y)`. -/
noncomputable def statDist (a : ℝ) (y : ℕ) : ℝ :=
  (Real.exp a - 1) ^ 2 / Real.exp a * (y * Real.exp (-(a * y)))

private lemma trapezoid_nonneg (m n y : ℕ) : 0 ≤ trapezoid m n y := by
  unfold trapezoid; positivity

private lemma trapezoid_eq_zero_of_le {m n y : ℕ} (hy : m + n ≤ y) : trapezoid m n y = 0 := by
  unfold trapezoid
  rw [Finset.card_eq_zero.2, Nat.cast_zero, zero_div]
  refine Finset.filter_eq_empty_iff.2 fun b hb => ?_
  simp only [mem_product, mem_Icc] at hb
  omega

private lemma trapezoid_zero (m n : ℕ) : trapezoid m n 0 = 0 := by
  unfold trapezoid
  rw [Finset.card_eq_zero.2, Nat.cast_zero, zero_div]
  refine Finset.filter_eq_empty_iff.2 fun b hb => ?_
  simp only [mem_product, mem_Icc] at hb
  omega

private lemma sum_trapezoid {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∑ y ∈ range (m + n), trapezoid m n y = 1 := by
  have hmaps : ((Icc 1 m ×ˢ Icc 1 n : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).MapsTo
      (fun b => b.1 + b.2 - 1) (range (m + n)) := by
    intro b hb
    simp only [coe_product, Set.mem_prod, mem_coe, mem_Icc] at hb
    simp only [coe_range, Set.mem_Iio]
    omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold trapezoid
  rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise hmaps,
    card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel]
  push_cast
  field_simp

private lemma sum_mul_trapezoid {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∑ y ∈ range (m + n), (y : ℝ) * trapezoid m n y = (m + n) / 2 := by
  have hmaps : ∀ b ∈ Icc 1 m ×ˢ Icc 1 n, b.1 + b.2 - 1 ∈ range (m + n) := by
    intro b hb
    simp only [mem_product, mem_Icc] at hb
    simp only [mem_range]
    omega
  have key : ∑ y ∈ range (m + n), (y : ℝ) * #{b ∈ Icc 1 m ×ˢ Icc 1 n | b.1 + b.2 - 1 = y} =
      ∑ b ∈ Icc 1 m ×ˢ Icc 1 n, ((b.1 + b.2 - 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.1 hb).2], Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  have gauss : ∀ k : ℕ, ∑ i ∈ Icc 1 k, (i : ℝ) = k * (k + 1) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
  have hsum : ∑ b ∈ Icc 1 m ×ˢ Icc 1 n, ((b.1 + b.2 - 1 : ℕ) : ℝ) = m * n * (m + n) / 2 := by
    rw [Finset.sum_product]
    have h : ∀ i ∈ Icc 1 m, ∑ j ∈ Icc 1 n, ((i + j - 1 : ℕ) : ℝ) =
        n * ((i : ℝ) - 1) + ∑ j ∈ Icc 1 n, (j : ℝ) := by
      intro i hi
      simp only [mem_Icc] at hi
      rw [Finset.sum_congr rfl fun j hj => by
        rw [Nat.cast_sub (by simp only [mem_Icc] at hj; omega)]]
      push_cast
      rw [Finset.sum_congr rfl fun (j : ℕ) _ =>
          show (i : ℝ) + (j : ℝ) - 1 = ((i : ℝ) - 1) + (j : ℝ) by ring,
        Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      gauss, gauss, Finset.sum_const, Nat.card_Icc]
    simp
    ring
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold trapezoid
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, key, hsum]
  field_simp

private lemma hasSum_mul_trapezoid (m n : ℕ) (w : ℕ → ℝ) :
    HasSum (fun y => w y * trapezoid m n y) (∑ y ∈ range (m + n), w y * trapezoid m n y) :=
  hasSum_sum_of_ne_finset_zero fun y hy => by
    simp only [mem_range, not_lt] at hy
    rw [trapezoid_eq_zero_of_le hy, mul_zero]

/-- The weighted sum over copy numbers of the recombination term of `p`, by summing first over the
copy number of the offspring. -/
private lemma hasSum_mul_recomb {p : ℕ → ℝ} (hp : ∀ y, 0 ≤ p y) (hp0 : p 0 = 0)
    {w : ℕ → ℝ} (hw : ∀ y, 0 ≤ w y) {h : ℕ × ℕ → ℝ}
    (hh : ∀ q : ℕ × ℕ, 1 ≤ q.1 → 1 ≤ q.2 → HasSum (fun y => w y * trapezoid q.1 q.2 y) (h q))
    {s : ℝ} (hs : HasSum (fun q : ℕ × ℕ => p q.1 * p q.2 * h q) s) :
    HasSum (fun y => w y * ∑' q : ℕ × ℕ, p q.1 * p q.2 * trapezoid q.1 q.2 y) s := by
  let F : (ℕ × ℕ) × ℕ → ℝ := fun z => w z.2 * (p z.1.1 * p z.1.2 * trapezoid z.1.1 z.1.2 z.2)
  have hF0 : 0 ≤ F := fun z =>
    mul_nonneg (hw _) (mul_nonneg (mul_nonneg (hp _) (hp _)) (trapezoid_nonneg _ _ _))
  have hrow : ∀ q : ℕ × ℕ, HasSum (fun y => F (q, y)) (p q.1 * p q.2 * h q) := by
    rintro ⟨m, n⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [F, hp0]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [F, hp0]
    convert (hh (m, n) hm hn).mul_left (p m * p n) using 1
    funext y
    simp only [F]
    ring
  have hFs : Summable F := (summable_prod_of_nonneg hF0).2
    ⟨fun q => (hrow q).summable, by simpa only [(hrow _).tsum_eq] using hs.summable⟩
  have hF : HasSum F s := by
    have h1 := hFs.hasSum
    rwa [hFs.tsum_prod' fun q => (hrow q).summable, tsum_congr fun q => (hrow q).tsum_eq,
      hs.tsum_eq] at h1
  have hG := (Equiv.prodComm ℕ (ℕ × ℕ)).hasSum_iff.2 hF
  convert hG.prod_fiberwise fun y => (hG.summable.prod_factor y).hasSum using 1
  funext y
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, F]
  rw [tsum_mul_left]

private lemma step_dist {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {p : ℕ → ℝ} (hp : ∀ y, 0 ≤ p y)
    (hp0 : p 0 = 0) (hp1 : HasSum p 1) {E : ℝ} (hE : HasSum (fun y : ℕ => (y : ℝ) * p y) E) :
    (∀ y, 0 ≤ step r p y) ∧ step r p 0 = 0 ∧ HasSum (step r p) 1 ∧
      HasSum (fun y : ℕ => (y : ℝ) * step r p y) E := by
  have hR0 : ∀ y, 0 ≤ ∑' q : ℕ × ℕ, p q.1 * p q.2 * trapezoid q.1 q.2 y := fun y =>
    tsum_nonneg fun q => mul_nonneg (mul_nonneg (hp _) (hp _)) (trapezoid_nonneg _ _ _)
  have hpp : HasSum (fun q : ℕ × ℕ => p q.1 * p q.2 * 1) 1 := by
    simpa using hp1.mul hp1 (hp1.summable.mul_of_nonneg hp1.summable hp hp)
  have hR1 := hasSum_mul_recomb hp hp0 (w := fun _ => 1) (fun _ => zero_le_one)
    (h := fun _ => 1) (fun q h1 h2 => by
      simpa only [sum_trapezoid h1 h2, one_mul] using hasSum_mul_trapezoid q.1 q.2 fun _ => 1) hpp
  simp only [one_mul] at hR1
  have hf : ∀ y : ℕ, 0 ≤ (y : ℝ) * p y := fun y => mul_nonneg (Nat.cast_nonneg _) (hp y)
  have hppm : HasSum (fun q : ℕ × ℕ => p q.1 * p q.2 * (((q.1 : ℝ) + q.2) / 2)) E := by
    have h1 := hE.mul hp1 (hE.summable.mul_of_nonneg hp1.summable hf hp)
    have h2 := hp1.mul hE (hp1.summable.mul_of_nonneg hE.summable hp hf)
    convert (h1.add h2).mul_left (1 / 2) using 1
    · funext q
      ring
    · ring
  have hRm := hasSum_mul_recomb hp hp0 (w := fun y => (y : ℝ)) (fun y => Nat.cast_nonneg y)
    (fun q h1 h2 => by
      simpa only [sum_mul_trapezoid h1 h2] using hasSum_mul_trapezoid q.1 q.2 fun y => (y : ℝ))
    hppm
  refine ⟨fun y => ?_, ?_, ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (by linarith) (hp y)) (mul_nonneg hr0 (hR0 y))
  · simp [step, hp0, trapezoid_zero]
  · convert (hp1.mul_left (1 - r)).add (hR1.mul_left r) using 1
    · funext y
      rfl
    · ring
  · convert (hE.mul_left (1 - r)).add (hRm.mul_left r) using 1
    · funext y
      simp only [step]
      ring
    · ring

private lemma exp_neg_mul_natCast (a : ℝ) (y : ℕ) : Real.exp (-(a * y)) = Real.exp (-a) ^ y := by
  rw [← Real.exp_nat_mul]
  ring_nf

private lemma statDist_eq (a : ℝ) (y : ℕ) :
    statDist a y = (1 - Real.exp (-a)) ^ 2 / Real.exp (-a) * (y * Real.exp (-a) ^ y) := by
  rw [statDist, exp_neg_mul_natCast, Real.exp_neg]
  have := Real.exp_pos a
  field_simp

private lemma hasSum_geometric_tail {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    HasSum (fun n : ℕ => if k ≤ n then x ^ n else 0) (x ^ k / (1 - x)) := by
  refine (hasSum_nat_add_iff' k).1 ?_
  have hs : ∑ i ∈ range k, (if k ≤ i then x ^ i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [mem_range] at hi
      simp [show ¬ k ≤ i by omega]
  rw [hs, sub_zero]
  have h : (fun n => if k ≤ n + k then x ^ (n + k) else 0) = fun n => x ^ k * x ^ n := by
    funext n
    simp only [show k ≤ n + k by omega, ↓reduceIte]
    rw [pow_add, mul_comm]
  rw [h, div_eq_mul_inv]
  exact (hasSum_geometric_of_lt_one hx0 hx1).mul_left (x ^ k)

private lemma card_filter_eq_sum (y m n : ℕ) :
    (#{b ∈ Icc 1 m ×ˢ Icc 1 n | b.1 + b.2 - 1 = y} : ℝ) =
      ∑ i ∈ Icc 1 y, if i ≤ m ∧ y + 1 - i ≤ n then (1 : ℝ) else 0 := by
  rw [← Finset.natCast_card_filter]
  congr 1
  apply Finset.card_nbij' (fun b => b.1) (fun i => (i, y + 1 - i))
  · intro b hb
    simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hb ⊢
    omega
  · intro i hi
    simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hi ⊢
    omega
  · intro b hb
    simp only [coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hb
    exact Prod.ext rfl (by simp only; omega)
  · intro i _
    rfl

/-- The recombination term of `statDist a` is `statDist a` itself. -/
private lemma hasSum_recomb_statDist {a : ℝ} (ha : 0 < a) (y : ℕ) :
    HasSum (fun q : ℕ × ℕ => statDist a q.1 * statDist a q.2 * trapezoid q.1 q.2 y)
      (statDist a y) := by
  set x := Real.exp (-a) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.2 (by linarith)
  let u : ℕ → ℕ → ℝ := fun k n => if k ≤ n then x ^ n else 0
  have hterm : ∀ q : ℕ × ℕ, statDist a q.1 * statDist a q.2 * trapezoid q.1 q.2 y =
      ((1 - x) ^ 2 / x) ^ 2 * ∑ i ∈ Icc 1 y, u i q.1 * u (y + 1 - i) q.2 := by
    rintro ⟨m, n⟩
    simp only [statDist_eq, trapezoid, card_filter_eq_sum]
    rw [← hx]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [CharP.cast_eq_zero, zero_mul, mul_zero]
      rw [Finset.sum_eq_zero fun i hi => by
        simp only [mem_Icc] at hi; simp [u, show ¬ i ≤ 0 by omega]]
      ring
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [CharP.cast_eq_zero, zero_mul, mul_zero]
      rw [Finset.sum_eq_zero fun i hi => by
        simp only [mem_Icc] at hi
        simp [u, show ¬ y + 1 - i ≤ 0 by omega]]
      ring
    have hu : ∀ i ∈ Icc 1 y, u i m * u (y + 1 - i) n =
        (if i ≤ m ∧ y + 1 - i ≤ n then (1 : ℝ) else 0) * (x ^ m * x ^ n) := by
      intro i _
      simp only [u]
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hu, ← Finset.sum_mul]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp
  have hsum : HasSum (fun q : ℕ × ℕ => ∑ i ∈ Icc 1 y, u i q.1 * u (y + 1 - i) q.2)
      (∑ i ∈ Icc 1 y, x ^ i / (1 - x) * (x ^ (y + 1 - i) / (1 - x))) := by
    refine hasSum_sum fun i _ => ?_
    have hu0 : ∀ k n, 0 ≤ u k n := fun k n => by
      simp only [u]
      split_ifs
      · positivity
      · rfl
    exact (hasSum_geometric_tail hx0.le hx1 i).mul (hasSum_geometric_tail hx0.le hx1 (y + 1 - i))
      ((hasSum_geometric_tail hx0.le hx1 i).summable.mul_of_nonneg
        (hasSum_geometric_tail hx0.le hx1 (y + 1 - i)).summable (hu0 i) (hu0 (y + 1 - i)))
  convert hsum.mul_left (((1 - x) ^ 2 / x) ^ 2) using 1
  · funext q
    exact hterm q
  · rw [Finset.sum_congr rfl fun i hi => by
      rw [div_mul_div_comm, ← pow_add, Nat.add_sub_cancel' (by simp only [mem_Icc] at hi; omega)],
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, statDist_eq, ← hx]
    have h1 : (1 : ℝ) - x ≠ 0 := by linarith
    field_simp
    ring

private lemma hasSum_statDist {a : ℝ} (ha : 0 < a) : HasSum (statDist a) 1 := by
  set x := Real.exp (-a) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hxn : ‖x‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hx0]
  convert (hasSum_coe_mul_geometric_of_norm_lt_one hxn).mul_left ((1 - x) ^ 2 / x) using 1
  · funext y
    rw [statDist_eq, ← hx]
  · have h1 : (1 : ℝ) - x ≠ 0 := by linarith
    field_simp

private lemma hasSum_mul_statDist {a : ℝ} (ha : 0 < a) :
    HasSum (fun y : ℕ => (y : ℝ) * statDist a y) ((1 + Real.exp (-a)) / (1 - Real.exp (-a))) := by
  set x := Real.exp (-a) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hxn : ‖x‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hx0]
  have h := (hasSum_pow_mul_geometric_of_norm_lt_one 2 hxn).mul_left ((1 - x) ^ 2 / x)
  have s0 : Nat.stirlingSecond 2 0 = 0 := by decide
  have s1 : Nat.stirlingSecond 2 1 = 1 := by decide
  have s2 : Nat.stirlingSecond 2 2 = 1 := by decide
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, s0, s1, s2] at h
  convert h using 1
  · funext y
    rw [statDist_eq, ← hx]
    ring
  · have h1 : (1 : ℝ) - x ≠ 0 := by linarith
    field_simp
    ring

private lemma inv_tanh_half {a : ℝ} (ha : 0 < a) :
    (Real.tanh (a / 2))⁻¹ = (1 + Real.exp (-a)) / (1 - Real.exp (-a)) := by
  have hu : Real.exp (a / 2) * Real.exp (-(a / 2)) = 1 := by rw [← Real.exp_add]; simp
  have hx : Real.exp (-a) = Real.exp (-(a / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have hv1 : Real.exp (-(a / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hu1 : 1 < Real.exp (a / 2) := Real.one_lt_exp_iff.2 (by linarith)
  have hv0 := Real.exp_pos (-(a / 2))
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, inv_div, hx,
    div_eq_div_iff (div_pos (sub_pos.2 (by linarith)) two_pos).ne' (sub_pos.2 (by nlinarith)).ne']
  linear_combination (-Real.exp (-(a / 2))) * hu

private lemma existsUnique_inv_tanh_half {E : ℝ} (hE : 1 < E) :
    ∃! a : ℝ, 0 < a ∧ (Real.tanh (a / 2))⁻¹ = E := by
  have key : ∀ a, 0 < a → ((Real.tanh (a / 2))⁻¹ = E ↔ Real.exp (-a) = (E - 1) / (E + 1)) := by
    intro a ha
    have hx1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    rw [inv_tanh_half ha, div_eq_iff (by linarith), eq_div_iff (by linarith)]
    constructor <;> intro h <;> linarith
  have hexp : Real.exp (-Real.log ((E + 1) / (E - 1))) = (E - 1) / (E + 1) := by
    rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) (by linarith)), inv_div]
  have hpos : 0 < Real.log ((E + 1) / (E - 1)) :=
    Real.log_pos ((one_lt_div (by linarith)).2 (by linarith))
  refine ⟨Real.log ((E + 1) / (E - 1)), ⟨hpos, (key _ hpos).2 hexp⟩, ?_⟩
  rintro b ⟨hb, hbE⟩
  have := Real.exp_injective (((key b hb).1 hbE).trans hexp.symm)
  linarith

private lemma bounds_of_inv_tanh_half {a E : ℝ} (ha : 0 < a) (hE : (Real.tanh (a / 2))⁻¹ = E) :
    2 / E < a ∧ a < 2 * E / (E ^ 2 - 1) := by
  set x := Real.exp (-a) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set z := Real.tanh (a / 2) with hzdef
  have hz : z = (1 - x) / (1 + x) := by rw [← inv_inv z, inv_tanh_half ha, ← hx, inv_div]
  have hz0 : 0 < z := by rw [hz]; exact div_pos (by linarith) (by linarith)
  have hz1 : z < 1 := by rw [hz, div_lt_one (by linarith)]; linarith
  have hlog : Real.log (1 + z) - Real.log (1 - z) = a := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have hxa : Real.exp a * x = 1 := by rw [hx, ← Real.exp_add]; simp
    have : (1 + z) / (1 - z) = Real.exp a := by
      rw [div_eq_iff (by linarith), hz]
      field_simp
      linear_combination (-2) * hxa
    rw [this, Real.log_exp]
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, hz1⟩)
  rw [hlog] at hs
  have hE' : E = z⁻¹ := by rw [← hE]
  have hz2 : z ^ 2 < 1 := by nlinarith
  have hg : HasSum (fun k : ℕ => 2 * z ^ (2 * k + 1)) (2 * z / (1 - z ^ 2)) := by
    convert (hasSum_geometric_of_lt_one (sq_nonneg z) hz2).mul_left (2 * z) using 1
    · funext k
      ring
    · ring
  have hlow : (fun k : ℕ => if k = 0 then 2 * z else 0) ≤
      fun k : ℕ => 2 * (1 / (2 * k + 1)) * z ^ (2 * k + 1) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · simp only [Nat.pos_iff_ne_zero.1 hk, ↓reduceIte]
      positivity
  have hup : (fun k : ℕ => 2 * (1 / (2 * k + 1)) * z ^ (2 * k + 1)) ≤
      fun k : ℕ => 2 * z ^ (2 * k + 1) := by
    intro k
    have h1 : (1 : ℝ) / (2 * k + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have h2 : 0 ≤ z ^ (2 * k + 1) := by positivity
    nlinarith
  have hz3 : 0 < z ^ 3 := pow_pos hz0 3
  have hl := hasSum_lt hlow (i := 1) (by norm_num; linarith) (hasSum_ite_eq 0 (2 * z)) hs
  have hu := hasSum_lt hup (i := 1) (by norm_num; linarith) hs hg
  rw [hE']
  constructor
  · rw [div_inv_eq_mul]
    linarith
  · have h3 : (1 : ℝ) - z ^ 2 ≠ 0 := by linarith
    have h4 : z⁻¹ ^ 2 - 1 ≠ 0 := by
      rw [inv_pow, sub_ne_zero]
      exact (one_lt_inv₀ (by positivity)).2 hz2 |>.ne'
    convert hu using 1
    field_simp

private lemma sum_antidiagonal_mul (y : ℕ) :
    ∑ q ∈ antidiagonal y, (q.1 : ℝ) * q.2 = ((y : ℝ) ^ 3 - y) / 6 := by
  have hT : ∀ n : ℕ, ∑ q ∈ antidiagonal n, (q.2 : ℝ) = n * (n + 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.Nat.sum_antidiagonal_succ, ih]
      push_cast
      ring
  induction y with
  | zero => simp
  | succ n ih =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Finset.sum_add_distrib, ih, hT]
    push_cast
    ring

private lemma sum_antidiagonal_statDist (a : ℝ) (y : ℕ) :
    ∑ q ∈ antidiagonal y, statDist a q.1 * statDist a q.2 =
      ((Real.exp a - 1) ^ 2 / Real.exp a) ^ 2 * (((y : ℝ) ^ 3 - y) / 6 * Real.exp (-(a * y))) := by
  have h : ∀ q ∈ antidiagonal y, statDist a q.1 * statDist a q.2 =
      ((Real.exp a - 1) ^ 2 / Real.exp a) ^ 2 * Real.exp (-(a * y)) * ((q.1 : ℝ) * q.2) := by
    intro q hq
    rw [Finset.mem_antidiagonal] at hq
    have he : Real.exp (-(a * q.1)) * Real.exp (-(a * q.2)) = Real.exp (-(a * y)) := by
      rw [← Real.exp_add, ← hq]
      push_cast
      ring_nf
    simp only [statDist]
    rw [← he]
    ring
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, sum_antidiagonal_mul]
  ring

/-- **Neutral copy-number distribution under unequal recombination.** Write
`T(y; m, n) = trapezoid m n y`, `step r` for the neutral recursion with recombination probability
`r`, `statDist a y = (e^a - 1)² / e^a · y e^(-a y)`, and `coth (a / 2) = (tanh (a / 2))⁻¹`.

1. For copy numbers `m, n ≥ 1`, `T(·; m, n)` sums to `1` and has mean `(m + n) / 2`.
2. Let `r ∈ [0, 1]`, and let `p` be nonnegative frequencies on the natural numbers with `p 0 = 0`,
   sum `1` and mean `E` (the sum `∑ y, y p y` converges to `E`). Then for every `t`, the
   frequencies `(step r)^[t] p` after `t` generations are nonnegative, vanish at `0`, sum to `1`
   and have mean `E`.
3. Let `a > 0`. Then `statDist a` is nonnegative, vanishes at `0` and sums to `1`;
   `step r (statDist a) = statDist a` for every real `r`; and the mean of `statDist a` is
   `coth (a / 2)`.
4. For every `E > 1` there is exactly one `a > 0` with `coth (a / 2) = E`.
5. If `a > 0` and `coth (a / 2) = E`, then `2 / E < a < 2 E / (E² - 1)`.
6. For every real `a` and natural number `y`,

   `∑ (y₁, y₂) with y₁ + y₂ = y, statDist a y₁ · statDist a y₂ =
     ((e^a - 1)² / e^a)² · (y³ - y) / 6 · e^(-a y)`.

Source: M. Otto, Y. Zheng, T. Wiehe, "Recombination, selection, and the evolution of tandem gene
arrays", Genetics 221(3) (2022) iyac052 (the version read): Methods, "Model", for the trapezoidal
law; Results, "y-only model", equation (4), and Proposition 1 with equation (5), with its proof in
the Appendix. The source's version: Proposition 1 states that the mean copy number stays constant
and that the stationary distribution is the discrete Gamma kernel of shape 2 with expected value
`E_{Y'}`, namely equation (5), `y' exp(-2 y' / E_{Y'}) / Z`. The Appendix derives the constant
mean from the mean `(m + n) / 2` of `T(·; m, n)`, defines `a = 2 / E_{Y'}` and checks that this
kernel is fixed by the recursion. The diploid law follows Proposition 1 as the convolution
`(y³ - y) / 6 · exp(-y / E_Y) / Z²`, with `E_Y = 2 E_{Y'}` (as printed). Parts 4 and 5, and the
mean `coth (a / 2)` in part 3, are derived here. -/
theorem neutral_copyNumber_distribution :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → HasSum (trapezoid m n) 1 ∧
      HasSum (fun y : ℕ => (y : ℝ) * trapezoid m n y) ((m + n) / 2)) ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ p : ℕ → ℝ, (∀ y, 0 ≤ p y) → p 0 = 0 → HasSum p 1 →
      ∀ E : ℝ, HasSum (fun y : ℕ => (y : ℝ) * p y) E → ∀ t : ℕ,
        (∀ y, 0 ≤ (step r)^[t] p y) ∧ (step r)^[t] p 0 = 0 ∧ HasSum ((step r)^[t] p) 1 ∧
          HasSum (fun y : ℕ => (y : ℝ) * (step r)^[t] p y) E) ∧
    (∀ a : ℝ, 0 < a → (∀ y, 0 ≤ statDist a y) ∧ statDist a 0 = 0 ∧ HasSum (statDist a) 1 ∧
      (∀ r : ℝ, step r (statDist a) = statDist a) ∧
      HasSum (fun y : ℕ => (y : ℝ) * statDist a y) (Real.tanh (a / 2))⁻¹) ∧
    (∀ E : ℝ, 1 < E → ∃! a : ℝ, 0 < a ∧ (Real.tanh (a / 2))⁻¹ = E) ∧
    (∀ a E : ℝ, 0 < a → (Real.tanh (a / 2))⁻¹ = E → 2 / E < a ∧ a < 2 * E / (E ^ 2 - 1)) ∧
    (∀ (a : ℝ) (y : ℕ), ∑ q ∈ antidiagonal y, statDist a q.1 * statDist a q.2 =
      ((Real.exp a - 1) ^ 2 / Real.exp a) ^ 2 * (((y : ℝ) ^ 3 - y) / 6 * Real.exp (-(a * y)))) := by
  refine ⟨fun m n hm hn => ⟨?_, ?_⟩, ?_, fun a ha => ⟨fun y => ?_, ?_, hasSum_statDist ha,
    fun r => ?_, ?_⟩, fun E hE => existsUnique_inv_tanh_half hE,
    fun a E ha hE => bounds_of_inv_tanh_half ha hE, sum_antidiagonal_statDist⟩
  · simpa only [one_mul, sum_trapezoid hm hn] using hasSum_mul_trapezoid m n fun _ => 1
  · simpa only [sum_mul_trapezoid hm hn] using hasSum_mul_trapezoid m n fun y => (y : ℝ)
  · intro r hr0 hr1 p hp hp0 hp1 E hE t
    induction t with
    | zero => exact ⟨hp, hp0, hp1, hE⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact step_dist hr0 hr1 ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
  · rw [statDist_eq]
    have := Real.exp_pos (-a)
    have : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    positivity
  · simp [statDist]
  · funext y
    rw [step, (hasSum_recomb_statDist ha y).tsum_eq]
    ring
  · rw [inv_tanh_half ha]
    exact hasSum_mul_statDist ha

end Domains.Biology.PopulationGenetics.UnequalRecombinationCopyNumber
