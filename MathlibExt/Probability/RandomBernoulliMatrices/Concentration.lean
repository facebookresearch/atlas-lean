/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomBernoulliMatrices.Basic
public import MathlibExt.Combinatorics.LittlewoodOfford
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Concentration of Bernoulli sums

* `levyConc_le_of_large_coords`: the case of the Lévy–Kolmogorov–Rogozin inequality
  (Lemma 3.1 of the paper) that the proof uses. If at least `|s| ≥ 1` coordinates of `x` have
  `|x i| ≥ r`, then `levyConc p x t ≤ C t / (r √(p |s|))` for `t ≥ r`. The proof goes through
  Erdős's sharp Littlewood–Offord bound (`littlewoodOffordSharpBound`) by writing a
  Bernoulli(`p`) variable as a Bernoulli(`2p`) selector times a fair coin (`bernExp_eq_and`).
* `threshold_le_of_mem_incomp`: Lemma 5.1 of the paper.

## Proof of `levyConc_le_of_large_coords`

Restrict to the coordinates in `s` (`levyConc_le_levyConc_subtype`) and write each
Bernoulli(`p`) coefficient as `d i && e i` with `d i` Bernoulli(`2p`) and `e i` a fair coin.
Given the selector `d`, the sum is a sum of fair Bernoulli multiples of the selected
coefficients; covering the window `[c - t, c + t]` by `O(t / r)` intervals of length `r` and
applying Erdős's bound to each gives `O(t / (r √k))` with `k` selected coordinates. A Chernoff
bound shows that fewer than `p |s|` coordinates are selected with probability at most
`exp (-p |s| / 4) ≤ 1 / √(p |s|)`.

## References

* K. Tikhomirov, *Singularity of random Bernoulli matrices*, Ann. of Math. 191 (2020),
  arXiv:1812.09016.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomBernoulliMatrices

open Finset

universe u

/-- Splitting a count over `Fin (m + 1) → Bool` by the first coordinate. -/
private theorem card_filter_fin_succ {m : ℕ} (P : (Fin (m + 1) → Bool) → Prop) [DecidablePred P] :
    (univ.filter P).card = (univ.filter (fun e : Fin m → Bool => P (Fin.cons true e))).card +
      (univ.filter (fun e : Fin m → Bool => P (Fin.cons false e))).card := by
  simp only [card_filter]
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ => Bool), Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

/-- Erdős's Littlewood–Offord bound with an arbitrary center, for coefficients of size at least
`2`. -/
private theorem card_signedSum_lt_one_le :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (b : Fin n → ℝ), (∀ i, 2 ≤ |b i|) → ∀ c : ℝ,
      ((univ.filter (fun ε : Fin n → Bool =>
        |c + ∑ i, (if ε i then (1 : ℝ) else -1) * b i| < 1)).card : ℝ) ≤
        A * 2 ^ n / Real.sqrt n := by
  obtain ⟨A, hA0, hA⟩ := MathlibExt.Combinatorics.ScottishBook179Wanted.littlewoodOffordSharpBound
  refine ⟨2 * A + 2, by positivity, ?_⟩
  intro n hn b hb c
  by_cases hc : 1 ≤ |c|
  · have h := hA n hn (Fin.cons c b) (fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hc
      · simp only [Fin.cons_succ]; linarith [hb j])
    simp only [Fin.cons_zero, Fin.cons_succ] at h
    refine h.trans ?_
    gcongr
    linarith
  · rw [not_le] at hc
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h := card_filter_le (univ : Finset (Fin (0 + 1) → Bool))
        (fun ε => |c + ∑ i, (if ε i then (1 : ℝ) else -1) * b i| < 1)
      simp only [card_univ, Fintype.card_pi, Fintype.card_bool, prod_const, Fintype.card_fin,
        zero_add, pow_one] at h
      have h' : ((univ.filter (fun ε : Fin (0 + 1) → Bool =>
          |c + ∑ i, (if ε i then (1 : ℝ) else -1) * b i| < 1)).card : ℝ) ≤ 2 := by
        exact_mod_cast h
      refine h'.trans ?_
      norm_num
      linarith
    · have key : ∀ c' : ℝ, 1 ≤ |c'| → ((univ.filter (fun e : Fin m → Bool =>
          |c' + ∑ i, (if e i then (1 : ℝ) else -1) * b i.succ| < 1)).card : ℝ) ≤
            A * 2 ^ m / Real.sqrt m := by
        intro c' hc'
        have h := hA m hm (Fin.cons c' (fun i => b i.succ)) (fun i => by
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using hc'
          · simp only [Fin.cons_succ]; linarith [hb j.succ])
        simpa using h
      have h0 := hb 0
      have hplus : 1 ≤ |c + b 0| := by
        have := abs_add_le (c + b 0) (-c)
        rw [abs_neg, show c + b 0 + -c = b 0 by ring] at this
        linarith
      have hminus : 1 ≤ |c + -b 0| := by
        have := abs_add_le (c + -b 0) (-c)
        rw [abs_neg, show c + -b 0 + -c = -b 0 by ring, abs_neg] at this
        linarith
      rw [card_filter_fin_succ]
      push_cast
      have e1 : (univ.filter (fun e : Fin m → Bool =>
          |c + ∑ i, (if (Fin.cons true e : Fin (m + 1) → Bool) i then (1 : ℝ) else -1) * b i| < 1))
          = univ.filter (fun e : Fin m → Bool =>
            |(c + b 0) + ∑ i, (if e i then (1 : ℝ) else -1) * b i.succ| < 1) := by
        refine filter_congr (fun e _ => ?_)
        simp [Fin.sum_univ_succ, add_assoc]
      have e2 : (univ.filter (fun e : Fin m → Bool =>
          |c + ∑ i, (if (Fin.cons false e : Fin (m + 1) → Bool) i then (1 : ℝ) else -1) * b i| < 1))
          = univ.filter (fun e : Fin m → Bool =>
            |(c + -b 0) + ∑ i, (if e i then (1 : ℝ) else -1) * b i.succ| < 1) := by
        refine filter_congr (fun e _ => ?_)
        simp [Fin.sum_univ_succ, add_assoc]
      rw [e1, e2]
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith)
      have hsm1 : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
      have hsq : Real.sqrt ((m : ℝ) + 1) ≤ 2 * Real.sqrt m := by
        rw [show (2 : ℝ) * Real.sqrt m = Real.sqrt (4 * m) by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      refine (add_le_add (key _ hplus) (key _ hminus)).trans ?_
      rw [← add_div, div_le_div_iff₀ hsm hsm1, pow_succ]
      have h2m : (0 : ℝ) < 2 ^ m := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg hA0 h2m.le)]

/-- Small-ball bound for fair Bernoulli coefficients: if all `n ≥ 1` coefficients have size at
least `r`, then `P(|∑ i, b i * y i - c| ≤ t) ≤ A (8 t / r + 1) / √n`. -/
private theorem smallBall_half_le :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (y : Fin n → ℝ) (r : ℝ), 0 < r → (∀ i, r ≤ |y i|) →
      ∀ c t : ℝ, 0 ≤ t → smallBall (1 / 2) y c t ≤ A * (8 * t / r + 1) / Real.sqrt n := by
  obtain ⟨A, hA0, hA⟩ := card_signedSum_lt_one_le
  refine ⟨A, hA0, fun n hn y r hr hy c t ht => ?_⟩
  set b : Fin n → ℝ := fun i => 2 * y i / r with hb_def
  have hb : ∀ i, 2 ≤ |b i| := by
    intro i
    simp only [hb_def]
    rw [abs_div, abs_mul, abs_of_pos hr, abs_two, le_div_iff₀ hr]
    linarith [hy i]
  set ctr : ℕ → ℝ := fun m => 2 / r * ∑ i, y i - 4 / r * c + 4 * t / r - m with hctr
  set M := ⌊8 * t / r⌋₊ with hM
  have hsigned : ∀ v : Fin n → Bool,
      ∑ i, (if v i then (1 : ℝ) else -1) * b i = 4 / r * bsum y v - 2 / r * ∑ i, y i := by
    intro v
    simp only [bsum, hb_def, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    cases v i <;> simp <;> ring
  have hcover : univ.filter (fun v : Fin n → Bool => |bsum y v - c| ≤ t) ⊆
      (range (M + 1)).biUnion (fun m => univ.filter (fun ε : Fin n → Bool =>
        |ctr m + ∑ i, (if ε i then (1 : ℝ) else -1) * b i| < 1)) := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    have hlo := neg_abs_le (bsum y v - c)
    have hhi := le_abs_self (bsum y v - c)
    set u := 4 / r * (bsum y v - c) + 4 * t / r with hu
    have hu' : u = 4 / r * (bsum y v - c + t) := by rw [hu]; ring
    have h4r : 0 < 4 / r := by positivity
    have hu0 : 0 ≤ u := by rw [hu']; exact mul_nonneg h4r.le (by linarith)
    have hu8 : u ≤ 8 * t / r := by
      rw [hu', show 8 * t / r = 4 / r * (2 * t) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) h4r.le
    simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and]
    refine ⟨⌊u⌋₊, Nat.lt_succ_of_le (Nat.floor_le_floor hu8), ?_⟩
    rw [hsigned]
    have h1 := Nat.floor_le hu0
    have h2 := Nat.lt_floor_add_one u
    have he : ctr ⌊u⌋₊ + (4 / r * bsum y v - 2 / r * ∑ i, y i) = u - ⌊u⌋₊ := by
      rw [hctr, hu]; ring
    rw [he, abs_lt]
    constructor <;> linarith
  have hcount : ((univ.filter (fun v : Fin n → Bool => |bsum y v - c| ≤ t)).card : ℝ) ≤
      (M + 1) * (A * 2 ^ n / Real.sqrt n) := by
    calc ((univ.filter (fun v : Fin n → Bool => |bsum y v - c| ≤ t)).card : ℝ)
        ≤ ((range (M + 1)).biUnion (fun m => univ.filter (fun ε : Fin n → Bool =>
            |ctr m + ∑ i, (if ε i then (1 : ℝ) else -1) * b i| < 1))).card := by
          exact_mod_cast card_le_card hcover
      _ ≤ ∑ m ∈ range (M + 1), ((univ.filter (fun ε : Fin n → Bool =>
            |ctr m + ∑ i, (if ε i then (1 : ℝ) else -1) * b i| < 1)).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ m ∈ range (M + 1), A * 2 ^ n / Real.sqrt n :=
          sum_le_sum (fun m _ => hA n hn b hb (ctr m))
      _ = (M + 1) * (A * 2 ^ n / Real.sqrt n) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have hweight : ∀ v : Fin n → Bool, wWeight (fun _ : Fin n => (1 / 2 : ℝ)) v = (1 / 2) ^ n := by
    intro v
    simp only [wWeight]
    rw [prod_congr rfl (fun i _ => show (if v i then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 by
      split_ifs <;> norm_num)]
    simp
  have hprob : smallBall (1 / 2) y c t =
      (1 / 2) ^ n * (univ.filter (fun v : Fin n → Bool => |bsum y v - c| ≤ t)).card := by
    simp only [smallBall, bernProb, wProb, Set.indicator_apply, Set.mem_ofPred_eq, hweight]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hM8 : (M : ℝ) ≤ 8 * t / r := Nat.floor_le (by positivity)
  have h2 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  rw [hprob]
  calc (1 / 2 : ℝ) ^ n * (univ.filter (fun v : Fin n → Bool => |bsum y v - c| ≤ t)).card
      ≤ (1 / 2) ^ n * ((M + 1) * (A * 2 ^ n / Real.sqrt n)) := by gcongr
    _ = (M + 1) * A * ((1 / 2) ^ n * 2 ^ n) / Real.sqrt n := by ring
    _ ≤ A * (8 * t / r + 1) / Real.sqrt n := by
      rw [h2, mul_one]
      exact div_le_div_of_nonneg_right (by nlinarith) hsn.le

/-- Chernoff bound for the Bernoulli(`2p`) selector: fewer than `p N` of `N` coordinates are
selected with probability at most `exp (-p N / 4)`. -/
private theorem bernProb_card_lt_le {κ : Type*} [Fintype κ] [DecidableEq κ] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) :
    bernProb (2 * p) {d : κ → Bool |
        ((univ.filter (fun i => d i = true)).card : ℝ) < p * Fintype.card κ} ≤
      Real.exp (-(p * Fintype.card κ) / 4) := by
  have hq : IsCoinVec (fun _ : κ => 2 * p) := isCoinVec_const (by linarith) (by linarith)
  set f : (κ → Bool) → ℝ := fun d => ∏ i, (if d i then Real.exp (-1) else 1) with hf_def
  have hf : ∀ d, f d = Real.exp (-((univ.filter (fun i => d i = true)).card : ℝ)) := by
    intro d
    rw [card_filter]
    push_cast
    rw [← sum_neg_distrib, Real.exp_sum]
    exact prod_congr rfl (fun i _ => by split_ifs <;> simp)
  have hf0 : ∀ d, 0 ≤ f d := fun d => by rw [hf]; exact (Real.exp_pos _).le
  have hEf : bernExp (2 * p) f = (1 - 2 * p * (1 - Real.exp (-1))) ^ Fintype.card κ := by
    have h := wExp_prod (fun _ : κ => 2 * p) (fun _ b => if b then Real.exp (-1) else 1)
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [hf_def]
    refine h.trans ?_
    rw [prod_const, card_univ]
    congr 1
    ring
  have hsub : {d : κ → Bool | ((univ.filter (fun i => d i = true)).card : ℝ) <
      p * Fintype.card κ} ⊆ {d | Real.exp (-(p * Fintype.card κ)) ≤ f d} := by
    intro d hd
    simp only [Set.mem_ofPred_eq] at hd ⊢
    rw [hf]
    exact Real.exp_le_exp.mpr (by linarith)
  have he1 : Real.exp (-1) ≤ 3 / 8 := by
    have h1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have h2 := Real.exp_one_gt_d9
    have h3 := Real.exp_pos (-1)
    nlinarith
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  have hN : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  calc bernProb (2 * p) {d : κ → Bool |
        ((univ.filter (fun i => d i = true)).card : ℝ) < p * Fintype.card κ}
      ≤ bernProb (2 * p) {d | Real.exp (-(p * Fintype.card κ)) ≤ f d} := wProb_mono hq hsub
    _ ≤ bernExp (2 * p) f / Real.exp (-(p * Fintype.card κ)) :=
        wProb_le_wExp_div hq hf0 (Real.exp_pos _)
    _ ≤ Real.exp (-(2 * p * (1 - Real.exp (-1)))) ^ Fintype.card κ /
          Real.exp (-(p * Fintype.card κ)) := by
        rw [hEf]
        gcongr
        · nlinarith
        · linarith [Real.add_one_le_exp (-(2 * p * (1 - Real.exp (-1))))]
    _ = Real.exp (Fintype.card κ * -(2 * p * (1 - Real.exp (-1))) - -(p * Fintype.card κ)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_sub]
    _ ≤ Real.exp (-(p * Fintype.card κ) / 4) := by
        apply Real.exp_le_exp.mpr
        have he : (0 : ℝ) ≤ 3 / 8 - Real.exp (-1) := by linarith
        nlinarith [mul_nonneg (mul_nonneg hp₀.le hN) he]

/-- `exp (-y / 4) ≤ 1 / √y` for `y > 0`. -/
private theorem exp_neg_div_four_le {y : ℝ} (hy : 0 < y) : Real.exp (-y / 4) ≤ 1 / Real.sqrt y := by
  have h1 := Real.add_one_le_exp (y / 4)
  have h2 : Real.sqrt y ≤ y / 4 + 1 := by
    nlinarith [Real.sq_sqrt hy.le, Real.sqrt_nonneg y, sq_nonneg (Real.sqrt y - 2)]
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hy), neg_div, Real.exp_neg, mul_comm, ← div_eq_mul_inv,
    div_le_one (Real.exp_pos _)]
  linarith


/-- The core estimate: if all `N ≥ 1` coordinates of `y` have size at least `r` and `r ≤ t`, then
`P(|∑ i, b i * y i - c| ≤ t) ≤ (9 A + 1) t / (r √(p N))` for Bernoulli(`p`) coefficients, where
`A` is the constant of the fair-coin bound `hA`. -/
private theorem smallBall_le_of_forall_le_abs {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ (n : ℕ), 1 ≤ n → ∀ (y : Fin n → ℝ) (r : ℝ), 0 < r → (∀ i, r ≤ |y i|) →
      ∀ c t : ℝ, 0 ≤ t → smallBall (1 / 2) y c t ≤ A * (8 * t / r + 1) / Real.sqrt n)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2)
    (y : κ → ℝ) {r : ℝ} (hr : 0 < r) (hy : ∀ i, r ≤ |y i|) (hκ : 0 < Fintype.card κ)
    (c : ℝ) {t : ℝ} (hrt : r ≤ t) :
    smallBall p y c t ≤ (9 * A + 1) * t / (r * Real.sqrt (p * Fintype.card κ)) := by
  set N : ℝ := (Fintype.card κ : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast hκ
  have hpN : 0 < p * N := mul_pos hp₀ hN0
  have hspN : 0 < Real.sqrt (p * N) := Real.sqrt_pos.mpr hpN
  have ht : 0 ≤ t := hr.le.trans hrt
  set S : Set (κ → Bool) := {v | |bsum y v - c| ≤ t} with hS
  set S₀ : Set (κ → Bool) := {d | ((univ.filter (fun i => d i = true)).card : ℝ) < p * N}
    with hS₀
  set B : ℝ := A * (8 * t / r + 1) with hB
  have hB0 : 0 ≤ B := mul_nonneg hA0 (by positivity)
  have hinner : ∀ d : κ → Bool,
      bernExp (1 / 2) (fun e => S.indicator 1 (fun i => d i && e i)) ≤
        S₀.indicator 1 d + B / Real.sqrt (p * N) := by
    intro d
    by_cases hd : d ∈ S₀
    · rw [Set.indicator_of_mem hd]
      have h1 : bernExp (1 / 2) (fun e => S.indicator 1 (fun i => d i && e i)) ≤ 1 := by
        refine (wExp_mono (isCoinVec_const (by norm_num) (by norm_num)) (g := fun _ => 1)
          (fun e => ?_)).trans (wExp_const _ _).le
        by_cases he : (fun i => d i && e i) ∈ S
        · simp [Set.indicator_of_mem he]
        · simp [Set.indicator_of_notMem he]
      have h2 : 0 ≤ B / Real.sqrt (p * N) := div_nonneg hB0 hspN.le
      simp only [Pi.one_apply]
      linarith
    · rw [Set.indicator_of_notMem hd, zero_add]
      set T : Finset κ := univ.filter (fun i => d i = true) with hT_def
      have hT : p * N ≤ T.card := not_lt.mp hd
      have hk : 1 ≤ T.card := by
        have : (0 : ℝ) < T.card := hpN.trans_le hT
        exact_mod_cast this
      let emb : Fin T.card ↪ κ := T.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
      have hbsum : ∀ e : κ → Bool, bsum y (fun i => d i && e i) = bsum (y ∘ emb) (e ∘ emb) := by
        intro e
        calc bsum y (fun i => d i && e i)
            = ∑ i ∈ T, (if e i = true then y i else 0) := by
              rw [hT_def, sum_filter]
              exact sum_congr rfl (fun i _ => by
                cases hdi : d i <;> cases hei : e i <;> simp [hdi, hei])
          _ = ∑ j : T, (if e j = true then y j else 0) := (sum_coe_sort T _).symm
          _ = bsum (y ∘ emb) (e ∘ emb) :=
              (Equiv.sum_comp T.equivFin.symm (fun j : T => if e j = true then y j else 0)).symm
      have heq : bernExp (1 / 2) (fun e => S.indicator 1 (fun i => d i && e i)) =
          smallBall (1 / 2) (y ∘ emb) c t := by
        have h1 : (fun e : κ → Bool => S.indicator 1 (fun i => d i && e i)) =
            fun e => {w : Fin T.card → Bool | |bsum (y ∘ emb) w - c| ≤ t}.indicator
              (1 : (Fin T.card → Bool) → ℝ) (e ∘ emb) := by
          funext e
          simp only [Set.indicator_apply, hS, Set.mem_ofPred_eq, hbsum, Pi.one_apply]
        rw [h1]
        unfold smallBall bernProb
        rw [wProb_eq_wExp]
        exact wExp_comp_embedding _ emb _
      rw [heq]
      calc smallBall (1 / 2) (y ∘ emb) c t ≤ A * (8 * t / r + 1) / Real.sqrt T.card :=
            hA _ hk _ r hr (fun i => hy _) c t ht
        _ ≤ B / Real.sqrt (p * N) :=
            div_le_div_of_nonneg_left hB0 hspN (Real.sqrt_le_sqrt hT)
  have hq : IsCoinVec (fun _ : κ => 2 * p) := isCoinVec_const (by linarith) (by linarith)
  have hmain : smallBall p y c t ≤ bernProb (2 * p) S₀ + B / Real.sqrt (p * N) := by
    calc smallBall p y c t = bernExp p (S.indicator 1) := wProb_eq_wExp _ _
      _ = bernExp (2 * p)
            (fun d => bernExp (1 / 2) (fun e => S.indicator 1 (fun i => d i && e i))) :=
          bernExp_eq_and p _
      _ ≤ bernExp (2 * p) (fun d => S₀.indicator 1 d + B / Real.sqrt (p * N)) := wExp_mono hq hinner
      _ = bernProb (2 * p) S₀ + B / Real.sqrt (p * N) :=
          (wExp_add _ _ _).trans (by rw [wExp_const, ← wProb_eq_wExp])
  have hchern : bernProb (2 * p) S₀ ≤ 1 / Real.sqrt (p * N) :=
    (bernProb_card_lt_le hp₀ hp₁).trans (exp_neg_div_four_le hpN)
  have htr : 1 ≤ t / r := (one_le_div hr).mpr hrt
  calc smallBall p y c t ≤ 1 / Real.sqrt (p * N) + B / Real.sqrt (p * N) := by linarith
    _ = (1 + B) / Real.sqrt (p * N) := by rw [add_div]
    _ ≤ (9 * A + 1) * (t / r) / Real.sqrt (p * N) := by
        apply div_le_div_of_nonneg_right _ hspN.le
        rw [hB]
        have : 8 * t / r = 8 * (t / r) := by ring
        rw [this]
        nlinarith
    _ = (9 * A + 1) * t / (r * Real.sqrt (p * N)) := by
        field_simp

/-- **Lévy concentration with many large coefficients** (the uses of the
Lévy–Kolmogorov–Rogozin inequality in Lemmas 4.4 and 5.1 of the paper). There is a universal
constant `C > 0` such that for every finite type `ι`, `p ∈ (0, 1/2]`, `x : ι → ℝ`, nonempty
`s : Finset ι` and `r > 0` with `r ≤ |x i|` for `i ∈ s`, and every `t ≥ r`,
`levyConc p x t ≤ C t / (r √(p |s|))`. -/
theorem levyConc_le_of_large_coords :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (p : ℝ), 0 < p → p ≤ 1 / 2 →
      ∀ (x : ι → ℝ) (s : Finset ι) (r : ℝ), 0 < r → s.Nonempty → (∀ i ∈ s, r ≤ |x i|) →
        ∀ t, r ≤ t → levyConc p x t ≤ C * t / (r * Real.sqrt (p * s.card)) := by
  obtain ⟨A, hA0, hA⟩ := smallBall_half_le
  refine ⟨9 * A + 1, by positivity, ?_⟩
  intro ι _ _ p hp₀ hp₁ x s r hr hs hxs t hrt
  have hcard : 0 < Fintype.card s := by rw [Fintype.card_coe]; exact hs.card_pos
  calc levyConc p x t ≤ levyConc p (fun i : s => x i) t :=
        levyConc_le_levyConc_subtype hp₀.le (by linarith) x s t
    _ ≤ (9 * A + 1) * t / (r * Real.sqrt (p * s.card)) := by
        apply levyConc_le_of_forall
        intro c
        have h := smallBall_le_of_forall_le_abs hA0 hA hp₀ hp₁ (fun i : s => x i) hr
          (fun i => hxs i i.2) hcard c hrt
        rwa [Fintype.card_coe] at h

/-- **Lemma 5.1 of the paper.** Let `p ∈ (0, 1/2]` and `δ, ν ∈ (0, 1]`. There are `K > 0` and
`L₀ ≥ 1` such that for `n ≥ 2`, `L ≥ L₀` and every `(δ, ν)`-incompressible unit vector `x` of
`ℝⁿ`, `threshold p x L ≤ K / √n`. -/
theorem threshold_le_of_mem_incomp {p δ ν : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hν₀ : 0 < ν) (hν₁ : ν ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ n : ℕ, 2 ≤ n → ∀ L, L₀ ≤ L →
      ∀ x ∈ Incomp n δ ν, threshold p (fun i => x i) L ≤ K / Real.sqrt n := by
  obtain ⟨C, hC, hLO⟩ := levyConc_le_of_large_coords.{0}
  have hpδ : 0 < Real.sqrt (p * δ) := Real.sqrt_pos.mpr (mul_pos hp₀ hδ₀)
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ₀
  have hK : 1 ≤ 1 / Real.sqrt δ := by
    rw [one_le_div hsδ, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hδ₁
  refine ⟨1 / Real.sqrt δ, by positivity, max 1 (C / (ν * Real.sqrt (p * δ))),
    le_max_left _ _, ?_⟩
  intro n hn L hL x hx
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  by_cases hδn : 1 ≤ δ * n
  · set s : Finset (Fin n) := univ.filter (fun i => ν / Real.sqrt n ≤ |x i|) with hs_def
    have hcard : δ * n ≤ s.card := by
      have h := le_ncard_of_mem_incomp hν₀.le hx
      rwa [← Finset.coe_filter_univ, Set.ncard_coe_finset] at h
    have hsne : s.Nonempty := by
      rw [← Finset.card_pos]
      exact_mod_cast (by linarith : (0 : ℝ) < s.card)
    have hr : 0 < ν / Real.sqrt n := div_pos hν₀ hsqn
    have hthr : threshold p (fun i => x i) L ≤ ν / Real.sqrt n := by
      apply threshold_le_of_forall hr.le
      intro t ht _
      have h1 := hLO (Fin n) p hp₀ hp₁ (fun i => x i) s (ν / Real.sqrt n) hr hsne
        (fun i hi => (mem_filter.mp hi).2) t ht.le
      refine h1.trans ?_
      have h2 : ν * Real.sqrt (p * δ) ≤ ν / Real.sqrt n * Real.sqrt (p * s.card) := by
        have h3 : Real.sqrt (p * δ) * Real.sqrt n ≤ Real.sqrt (p * s.card) := by
          rw [← Real.sqrt_mul (mul_pos hp₀ hδ₀).le]
          exact Real.sqrt_le_sqrt (by nlinarith)
        rw [div_mul_eq_mul_div, le_div_iff₀ hsqn]
        nlinarith
      have ht0 : 0 < t := hr.trans ht
      calc C * t / (ν / Real.sqrt n * Real.sqrt (p * s.card))
          ≤ C * t / (ν * Real.sqrt (p * δ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h2
        _ = C / (ν * Real.sqrt (p * δ)) * t := by ring
        _ ≤ L * t := by
            gcongr
            exact (le_max_right _ _).trans hL
    calc threshold p (fun i => x i) L ≤ ν / Real.sqrt n := hthr
      _ ≤ (1 / Real.sqrt δ) / Real.sqrt n := by
          gcongr
          linarith
  · rw [not_le] at hδn
    calc threshold p (fun i => x i) L ≤ 1 := threshold_le_one _ _ _
      _ ≤ (1 / Real.sqrt δ) / Real.sqrt n := by
        rw [le_div_iff₀ hsqn]
        have h1 : Real.sqrt δ * Real.sqrt n < 1 := by
          rw [← Real.sqrt_mul hδ₀.le, Real.sqrt_lt' one_pos]
          simpa using hδn
        have h2 : Real.sqrt n ≤ 1 / Real.sqrt δ := by
          rw [le_div_iff₀ hsδ]
          linarith
        linarith

end MathlibExt.Probability.RandomBernoulliMatrices
