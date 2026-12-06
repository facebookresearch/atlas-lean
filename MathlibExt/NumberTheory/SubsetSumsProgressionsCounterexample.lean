/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Pairing
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Nat

/-!
# Subset sums in every progression without completeness

We formalize the refutation of Erdős Problem 253. The construction uses the idea in
Theorem II of J. W. S. Cassels, *On the representation of integers as the sums of
distinct summands taken from a fixed set*, Acta Sci. Math. (Szeged) 21 (1960), 111–124.

Fibonacci convergents to the inverse golden ratio give a quantitative bound for finding
near-integer multiples in any residue class. In increasing polynomial windows, choose one
term in a scheduled progression, with summable approximation errors. Every progression
occurs infinitely often, while each finite subset sum is close to an integer after rotation.
A term plus one is therefore never a subset sum. We do not formalize Cassels's stronger
bounds on the gaps or on the density of the subset sums.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SubsetSumsProgressionsCompletenessErdosProblem253Wanted

open Filter Topology

/-- The sums `∑_{i ∈ S} a i` of finitely many distinct terms of `a` (the empty sum is `0`). -/
def subsetSums (a : ℕ → ℕ) : Set ℕ :=
  {n | ∃ S : Finset ℕ, ∑ i ∈ S, a i = n}

/-- Erdős Problem 253: if `1 ≤ a 0 < a 1 < ⋯` satisfy `a (i + 1) / a i → 1` and every infinite
arithmetic progression `r, r + d, r + 2d, …` (`d ≥ 1`) contains infinitely many sums of distinct
terms, then every sufficiently large integer is a sum of distinct terms. -/
def subsetSumsInAllProgressionsImpliesComplete : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a → 1 ≤ a 0 →
    Tendsto (fun i => (a (i + 1) : ℝ) / a i) atTop (𝓝 1) →
    (∀ r d : ℕ, 1 ≤ d → {m ∈ subsetSums a | ∃ j : ℕ, m = r + j * d}.Infinite) →
    ∀ᶠ n in atTop, n ∈ subsetSums a

private noncomputable abbrev rotation : ℝ := -Real.goldenConj

private lemma rotation_bounds : 1 / 3 ≤ rotation ∧ rotation ≤ 2 / 3 := by
  have ha : (5 : ℝ) / 3 ≤ Real.sqrt 5 := by
    rw [← Real.sqrt_sq (show 0 ≤ (5 : ℝ) / 3 by norm_num)]
    apply Real.sqrt_le_sqrt
    norm_num
  have hb : Real.sqrt 5 ≤ (7 : ℝ) / 3 := by
    rw [← Real.sqrt_sq (show 0 ≤ (7 : ℝ) / 3 by norm_num)]
    apply Real.sqrt_le_sqrt
    norm_num
  change 1 / 3 ≤ -((1 - Real.sqrt 5) / 2) ∧ -((1 - Real.sqrt 5) / 2) ≤ 2 / 3
  constructor <;> linarith

private lemma fib_approximation (n : ℕ) :
    (Nat.fib (n + 1) : ℝ) * |(Nat.fib (n + 1) : ℝ) * rotation - Nat.fib n| ≤ 1 := by
  have hq : (Nat.fib (n + 1) : ℝ) ≤ Real.goldenRatio ^ n := by
    have hn : Real.goldenConj * (Nat.fib n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg Real.goldenConj_neg.le (by positivity)
    linarith only [Real.fib_succ_sub_goldenConj_mul_fib n, hn]
  have hα : 0 ≤ rotation := neg_nonneg.mpr Real.goldenConj_neg.le
  have herr : |(Nat.fib (n + 1) : ℝ) * rotation - Nat.fib n| = rotation ^ (n + 1) := by
    rw [show (Nat.fib (n + 1) : ℝ) * rotation - Nat.fib n =
        -(Real.goldenConj * (Nat.fib (n + 1) : ℝ) + Nat.fib n) by
      dsimp [rotation]
      ring, abs_neg, Real.goldenConj_mul_fib_succ_add_fib, abs_pow,
      abs_of_neg Real.goldenConj_neg]
  rw [herr]
  calc
    _ ≤ Real.goldenRatio ^ n * rotation ^ (n + 1) :=
      mul_le_mul_of_nonneg_right hq (pow_nonneg hα _)
    _ = rotation := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      have he : Real.goldenRatio * rotation = 1 := by
        rw [rotation, mul_neg, Real.goldenRatio_mul_goldenConj, neg_neg]
      rw [he, one_pow, one_mul]
    _ ≤ 1 := rotation_bounds.2.trans (by norm_num)

-- Find the first Fibonacci denominator at least `M`; consecutive terms grow at most twofold.
private lemma fib_in_window {M : ℕ} (hM : 2 ≤ M) : ∃ n : ℕ,
    M ≤ Nat.fib (n + 1) ∧ Nat.fib (n + 1) < 2 * M := by
  have hex : ∃ i : ℕ, M ≤ Nat.fib i := by
    exact ⟨M + 5, (Nat.le_add_right _ _).trans (Nat.le_fib_self (by omega))⟩
  have hd := Nat.find_spec hex
  have hp : 2 ≤ Nat.find hex := by
    by_contra! h
    obtain hc | hc : Nat.find hex = 0 ∨ Nat.find hex = 1 := by omega
    · simp [hc] at hd
      omega
    · simp [hc] at hd
      omega
  let n := Nat.find hex - 1
  have hn : n + 1 = Nat.find hex := by dsimp [n]; omega
  have hp' : Nat.fib n < M := by
    apply Nat.lt_of_not_ge
    exact Nat.find_min hex (by omega : n < Nat.find hex)
  have hnz : n ≠ 0 := by omega
  refine ⟨n, ?_, ?_⟩
  · simpa only [hn] using hd
  · rw [Nat.fib_add_one hnz]
    have hcomp : Nat.fib (n - 1) ≤ Nat.fib n := Nat.fib_mono (Nat.sub_le ..)
    omega

-- A complete set of residues is reached by multiplying by a numerator coprime to the denominator.
private lemma residue_hit {p q : ℕ} (hq : 0 < q) (hcop : p.Coprime q) (l : ℤ) :
    ∃ j : ℕ, j < q ∧ ∃ k : ℤ, (j : ℤ) * p = l + q * k := by
  have hbez : (p : ℤ) * p.gcdA q + (q : ℤ) * p.gcdB q = 1 := by
    have h := (Nat.gcd_eq_gcd_ab p q).symm
    rw [show p.gcd q = 1 from hcop, Nat.cast_one] at h
    exact h
  let t := l * p.gcdA q
  let j := (t % q).toNat
  let k := -(l * p.gcdB q + (t / q) * p)
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hj : (j : ℤ) = t % q := Int.toNat_of_nonneg (Int.emod_nonneg t hq'.ne')
  have hjq : j < q := by
    apply Int.ofNat_lt.mp
    rw [hj]
    exact Int.emod_lt t hq'.ne'
  refine ⟨j, hjq, k, ?_⟩
  calc
    _ = (t - (q : ℤ) * (t / q)) * p := by rw [hj, Int.emod_def]
    _ = l * ((p : ℤ) * p.gcdA q + (q : ℤ) * p.gcdB q) + (q : ℤ) * k := by
      dsimp [t, k]
      ring
    _ = _ := by rw [hbez, mul_one]

private lemma window (N d K : ℕ) (hd : 0 < d) (hK : 0 < K) :
    ∃ j : ℕ, j < 8 * d * K ∧ ∃ z : ℤ,
      |((N + j * d : ℕ) : ℝ) * rotation - z| ≤ (1 : ℝ) / K := by
  have hm : 2 ≤ 2 * d * K := by
    have hdK : 1 ≤ d * K := Nat.mul_pos hd hK
    rw [mul_assoc]
    omega
  obtain ⟨n, hn, hupper⟩ := fib_in_window hm
  let q := Nat.fib (n + 1)
  let p := Nat.fib n
  have hq : 0 < q := (show 0 < 2 by decide).trans_le (hm.trans hn)
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  let x : ℝ := -((q : ℝ) * N * rotation) / d
  let l : ℤ := ⌊x⌋
  obtain ⟨j, hj, k, he⟩ := residue_hit hq (Nat.fib_coprime_fib_succ n) l
  have hj' : j < 8 * d * K := calc
    _ < q := hj
    _ < 2 * (2 * d * K) := hupper
    _ ≤ _ := by
      rw [show 2 * (2 * d * K) = 4 * d * K by ring]
      exact Nat.mul_le_mul_right K (Nat.mul_le_mul_right d (by decide))
  let z : ℤ := (d : ℤ) * k
  have h₁ : |(q : ℝ) * N * rotation + d * (l : ℝ)| ≤ d := by
    have hx : (d : ℝ) * x = -((q : ℝ) * N * rotation) := by
      dsimp [x]
      field_simp
    have hlo := mul_le_mul_of_nonneg_left (Int.floor_le x) hdr.le
    have hhi := mul_lt_mul_of_pos_left (Int.lt_floor_add_one x) hdr
    change (d : ℝ) * (l : ℝ) ≤ (d : ℝ) * x at hlo
    change (d : ℝ) * x < (d : ℝ) * ((l : ℝ) + 1) at hhi
    exact abs_le.mpr ⟨by linarith only [hx, hhi], by linarith only [hx, hlo]⟩
  have h₂ : |(d : ℝ) * j * ((q : ℝ) * rotation - p)| ≤ d := calc
    _ = (d : ℝ) * ((j : ℝ) * |(q : ℝ) * rotation - p|) := by
      rw [mul_assoc, abs_mul, abs_mul, abs_of_pos hdr, abs_of_nonneg (Nat.cast_nonneg j)]
    _ ≤ (d : ℝ) * ((q : ℝ) * |(q : ℝ) * rotation - p|) := by gcongr
    _ ≤ (d : ℝ) * 1 := mul_le_mul_of_nonneg_left (fib_approximation n) hdr.le
    _ = _ := mul_one _
  have he' : (j : ℝ) * p = (l : ℝ) + q * (k : ℝ) := by exact_mod_cast he
  have heq : (q : ℝ) * (((N + j * d : ℕ) : ℝ) * rotation - z) =
      ((q : ℝ) * N * rotation + d * (l : ℝ)) + (d : ℝ) * j * ((q : ℝ) * rotation - p) := by
    simp only [z, Nat.cast_add, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    calc
      _ = (q : ℝ) * N * rotation + d * ((j : ℝ) * p - q * (k : ℝ)) +
          (d : ℝ) * j * ((q : ℝ) * rotation - p) := by ring
      _ = _ := by rw [he']; ring
  have hs := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  rw [← heq, abs_mul, abs_of_pos hqr] at hs
  refine ⟨j, hj', z, (le_div_iff₀ hKr).mpr ?_⟩
  have hqlo : (2 : ℝ) * d * K ≤ q := by exact_mod_cast hn
  apply le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * d by positivity)
  calc
    _ = ((2 : ℝ) * d * K) * |((N + j * d : ℕ) : ℝ) * rotation - z| := by ring
    _ ≤ (q : ℝ) * |((N + j * d : ℕ) : ℝ) * rotation - z| :=
      mul_le_mul_of_nonneg_right hqlo (abs_nonneg _)
    _ ≤ _ := by linarith only [hs]

/-- A fixed rotation visits each arithmetic progression within a polynomial window. -/
private theorem exists_rotation_window : ∃ α : ℝ, 1 / 3 ≤ α ∧ α ≤ 2 / 3 ∧
    ∀ N d K : ℕ, 0 < d → 0 < K → ∃ j : ℕ, j < 8 * d * K ∧ ∃ z : ℤ,
      |((N + j * d : ℕ) : ℝ) * α - z| ≤ (1 : ℝ) / K :=
  ⟨rotation, rotation_bounds.1, rotation_bounds.2, window⟩

/-- Cycle through all pairs by making the distance from a square the pair's code. -/
private def schedule (n : ℕ) : ℕ × ℕ := Nat.unpair (n - (Nat.sqrt n) * (Nat.sqrt n))

private lemma schedule_le (n : ℕ) : (schedule n).1 ≤ n ∧ (schedule n).2 ≤ n :=
  ⟨(Nat.unpair_left_le _).trans (Nat.sub_le ..), (Nat.unpair_right_le _).trans (Nat.sub_le ..)⟩

private lemma schedule_far (r s N : ℕ) : ∃ n ≥ N, schedule n = (r, s) := by
  let c := Nat.pair r s
  let t := N + c + 1
  have hct : c ≤ t + t := by dsimp [t]; omega
  have hNt : N ≤ t := by dsimp [t]; omega
  refine ⟨t * t + c, hNt.trans ((Nat.le_mul_self t).trans (Nat.le_add_right _ _)), ?_⟩
  simp only [schedule, Nat.sqrt_add_eq _ hct, Nat.add_sub_cancel_left, c, Nat.unpair_pair]

private def left (n : ℕ) : ℕ := 1000 * (n + 1) ^ 5

private def precision (n : ℕ) : ℕ := 24 * (n + 1) * (n + 2)

private lemma left_gap (n : ℕ) : left n + 1000 * (n + 1) ^ 4 ≤ left (n + 1) := by
  simp only [left]
  nlinarith [show 0 ≤ n ^ 3 by positivity, show 0 ≤ n ^ 4 by positivity,
    show 0 ≤ n ^ 2 by positivity]

/-- Assemble a term in the assigned progression and polynomial window. -/
private lemma pick_term (α : ℝ)
    (hit : ∀ N d K : ℕ, 0 < d → 0 < K →
      ∃ j : ℕ, j < 8 * d * K ∧ ∃ z : ℤ,
        |((N + j * d : ℕ) : ℝ) * α - z| ≤ (1 : ℝ) / K)
    (n : ℕ) : ∃ a : ℕ, left n ≤ a ∧ a < left (n + 1) ∧
      (∃ t : ℕ, a = (schedule n).1 + t * ((schedule n).2 + 1)) ∧
      ∃ z : ℤ, |(a : ℝ) * α - z| ≤ (1 : ℝ) / precision n := by
  let r := (schedule n).1
  let d := (schedule n).2 + 1
  let K := precision n
  have hr : r ≤ n := (schedule_le n).1
  have hd : d ≤ n + 1 := Nat.succ_le_succ (schedule_le n).2
  have hdpos : 0 < d := Nat.succ_pos _
  have hK : 0 < K := by dsimp [K, precision]; positivity
  let N := r + (left n / d + 1) * d
  have hlow : left n ≤ N := by
    have h := Nat.mod_lt (left n) hdpos
    have he := Nat.mod_add_div (left n) d
    dsimp only [N]
    rw [Nat.add_mul, one_mul, Nat.mul_comm (left n / d) d]
    omega
  have hhigh : N ≤ left n + r + d := by
    have he := Nat.mod_add_div (left n) d
    dsimp only [N]
    rw [Nat.add_mul, one_mul, Nat.mul_comm (left n / d) d]
    omega
  obtain ⟨j, hj, z, hz⟩ := hit N d K hdpos hK
  have hk : K ≤ 48 * (n + 1) ^ 2 := by
    dsimp [K, precision]
    nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2)]
  have hcost : j * d ≤ 384 * (n + 1) ^ 4 := calc
    j * d ≤ (8 * d * K) * d := Nat.mul_le_mul_right _ hj.le
    _ ≤ (8 * (n + 1) * (48 * (n + 1) ^ 2)) * (n + 1) := by gcongr
    _ = 384 * (n + 1) ^ 4 := by ring
  have hsmall : r + d ≤ 2 * (n + 1) ^ 4 := by
    have hfour : n + 1 ≤ (n + 1) ^ 4 := by
      nlinarith [Nat.zero_le n, Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 4)]
    omega
  have hlt : N + j * d < left (n + 1) := by
    have hgap := left_gap n
    have hpos : 0 < (n + 1) ^ 4 := by positivity
    omega
  refine ⟨N + j * d, le_trans hlow (Nat.le_add_right _ _), hlt, ?_, z, hz⟩
  refine ⟨left n / d + 1 + j, ?_⟩
  change N + j * d = r + (left n / d + 1 + j) * d
  simp [N, Nat.add_mul, Nat.add_assoc]

private lemma precision_real (n : ℕ) : (precision n : ℝ) = 24 * (n + 1) * (n + 2) := by
  simp [precision]

private lemma sum_budget_range (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 : ℝ) / precision n = 1 / 24 - 1 / (24 * ((N : ℝ) + 1)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, precision_real, Nat.cast_succ]
    have h₁ : 0 < (N : ℝ) + 1 := by positivity
    have h₂ : 0 < (N : ℝ) + 2 := by positivity
    field_simp
    ring

private lemma sum_budget (S : Finset ℕ) : ∑ n ∈ S, (1 : ℝ) / precision n ≤ 1 / 24 := by
  let N := S.sup id + 1
  have hsub : S ⊆ Finset.range N := by
    intro n hn
    have hn' : n ≤ S.sup id := Finset.le_sup (f := id) hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hn')
  calc
    _ ≤ ∑ n ∈ Finset.range N, (1 : ℝ) / precision n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 / 24 := by
      rw [sum_budget_range]
      exact sub_le_self _ (by positivity)

private lemma far_from_integer {α : ℝ} (h₁ : 1 / 3 ≤ α) (h₂ : α ≤ 2 / 3) (z : ℤ) :
    1 / 3 ≤ |α - z| := by
  by_cases hz : z ≤ 0
  · have hz' : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    exact le_trans (by linarith : 1 / 3 ≤ α - z) (le_abs_self _)
  · have hz' : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
    exact le_trans (by linarith : 1 / 3 ≤ -(α - z)) (neg_le_abs _)

private lemma approximates_sum (α : ℝ) (a : ℕ → ℕ) (z : ℕ → ℤ)
    (hz : ∀ n, |(a n : ℝ) * α - z n| ≤ (1 : ℝ) / precision n) (S : Finset ℕ) :
    |((∑ n ∈ S, a n : ℕ) : ℝ) * α - ((∑ n ∈ S, z n : ℤ) : ℝ)| ≤ 1 / 24 := by
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun n _ => hz n)).trans
    (sum_budget S))

private lemma positive_left (n : ℕ) : 0 < left n := by
  simp only [left]
  positivity

private lemma tendsto_ratio (a : ℕ → ℕ) (ha : StrictMono a)
    (hl : ∀ n, left n ≤ a n) (hu : ∀ n, a n < left (n + 1)) :
    Tendsto (fun n => (a (n + 1) : ℝ) / a n) atTop (𝓝 1) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ)) b] with n h
    linarith only [h]
  have hinv : Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnat
  have hlim : Tendsto (fun n : ℕ => (1 + 2 / ((n : ℝ) + 1)) ^ 5) atTop (𝓝 1) := by
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [add_zero, one_pow] using (hconst.add hinv).pow 5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim ?_ ?_
  · intro n
    have hpos : (0 : ℝ) < a n := by exact_mod_cast (positive_left n).trans_le (hl n)
    exact (one_le_div hpos).2 (by exact_mod_cast (ha (Nat.lt_succ_self n)).le)
  · intro n
    have hp : (0 : ℝ) < left n := by exact_mod_cast positive_left n
    have hpa : (0 : ℝ) < a n := by exact_mod_cast (positive_left n).trans_le (hl n)
    calc
      _ ≤ (left (n + 1 + 1) : ℝ) / left n := by
        apply div_le_div₀ (by positivity) (by exact_mod_cast (hu (n + 1)).le) hp
        exact_mod_cast hl n
      _ = _ := by
        push_cast [left]
        rw [show (n : ℝ) + 1 + 1 + 1 = ((n : ℝ) + 1) + 2 by ring]
        rw [show ((n : ℝ) + 1 + 2) = ((n : ℝ) + 1) * (1 + 2 / ((n : ℝ) + 1)) by
          field_simp, mul_pow]
        have hh : ((n : ℝ) + 1) ^ 5 ≠ 0 := by positivity
        field_simp

private lemma infinite_progression (a : ℕ → ℕ) (hl : ∀ n, left n ≤ a n)
    (ha : ∀ n, ∃ t : ℕ, a n = (schedule n).1 + t * ((schedule n).2 + 1))
    (r d : ℕ) (hd : 1 ≤ d) :
    {m : ℕ | (∃ S : Finset ℕ, ∑ i ∈ S, a i = m) ∧ ∃ t : ℕ, m = r + t * d}.Infinite := by
  intro hfinite
  obtain ⟨N, hN⟩ := hfinite.bddAbove
  obtain ⟨n, hn, hs⟩ := schedule_far r (d - 1) (N + 1)
  have hna : n ≤ a n := by
    apply le_trans _ (hl n)
    simp only [left]
    nlinarith [Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 4), Nat.zero_le (n ^ 5)]
  obtain ⟨t, ht⟩ := ha n
  have hmem : a n ∈ {m : ℕ | (∃ S : Finset ℕ, ∑ i ∈ S, a i = m) ∧
      ∃ t : ℕ, m = r + t * d} := by
    refine ⟨⟨{n}, by simp⟩, t, ?_⟩
    simpa [hs, Nat.sub_add_cancel hd] using ht
  have hcontra : a n ≤ N := hN hmem
  omega

/-- Conditional assembly of the counterexample from the quantitative rotation window. -/
private theorem assembled (α : ℝ) (h₁ : 1 / 3 ≤ α) (h₂ : α ≤ 2 / 3)
    (hit : ∀ N d K : ℕ, 0 < d → 0 < K →
      ∃ j : ℕ, j < 8 * d * K ∧ ∃ z : ℤ,
        |((N + j * d : ℕ) : ℝ) * α - z| ≤ (1 : ℝ) / K) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ 1 ≤ a 0 ∧
      Tendsto (fun n => (a (n + 1) : ℝ) / a n) atTop (𝓝 1) ∧
      (∀ r d : ℕ, 1 ≤ d →
        {m : ℕ | (∃ S : Finset ℕ, ∑ i ∈ S, a i = m) ∧ ∃ t : ℕ, m = r + t * d}.Infinite) ∧
      ¬ ∀ᶠ m : ℕ in atTop, ∃ S : Finset ℕ, ∑ i ∈ S, a i = m := by
  choose a ha hb hc z hz using pick_term α hit
  have ham : StrictMono a := strictMono_nat_of_lt_succ (fun n => (hb n).trans_le (ha (n + 1)))
  refine ⟨a, ham, (positive_left 0).trans_le (ha 0), tendsto_ratio a ham ha hb,
    infinite_progression a ha hc, ?_⟩
  intro complete
  obtain ⟨N, hN⟩ := eventually_atTop.1 complete
  have hn : N ≤ a N + 1 := by
    have h := ha N
    unfold left at h
    nlinarith [Nat.zero_le (N ^ 2), Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 4), Nat.zero_le (N ^ 5)]
  obtain ⟨S, hS⟩ := hN (a N + 1) hn
  have hopen := approximates_sum α a z hz S
  rw [hS, Nat.cast_add, Nat.cast_one] at hopen
  have hunit : |(a N : ℝ) * α - z N| ≤ 1 / 24 := (hz N).trans (by
    rw [precision_real]
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith [show 0 ≤ (N : ℝ) by positivity, sq_nonneg (N : ℝ)])
  have heq : α - (((∑ n ∈ S, z n : ℤ) - z N : ℤ) : ℝ) =
      ((a N + 1 : ℝ) * α - ((∑ n ∈ S, z n : ℤ) : ℝ)) - ((a N : ℝ) * α - z N) := by
    push_cast
    ring
  have hclose := (abs_sub _ _).trans (add_le_add hopen hunit)
  have hfar := far_from_integer h₁ h₂ ((∑ n ∈ S, z n : ℤ) - z N)
  rw [heq] at hfar
  linarith

/-- Erdős Problem 253 is false. A strictly increasing positive sequence with successive ratios
tending to `1` can meet every infinite arithmetic progression infinitely often while its
subset sums still omit arbitrarily large integers. -/
theorem subsetSumsInAllProgressionsImpliesComplete_refuted :
    ¬ subsetSumsInAllProgressionsImpliesComplete := by
  intro complete
  obtain ⟨α, h₁, h₂, hit⟩ := exists_rotation_window
  obtain ⟨a, hmono, hpos, hratio, hprogressions, hnot⟩ := assembled α h₁ h₂ hit
  exact hnot (complete a hmono hpos hratio hprogressions)

end MathlibExt.NumberTheory.SubsetSumsProgressionsCompletenessErdosProblem253Wanted
