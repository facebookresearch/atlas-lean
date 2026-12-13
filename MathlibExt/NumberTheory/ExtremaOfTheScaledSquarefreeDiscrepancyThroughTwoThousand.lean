/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Finite extrema in the squarefree counting error -/

namespace MetaMathlibExt
open Finset ArithmeticFunction
private def pref {R : Type} [AddCommMonoid R] (f : ℕ → R) (x : ℕ) :=
  ∑ d ∈ Icc 1 x, f d

private def go {R : Type} [Add R] (f : ℕ → R) (x : ℕ) (v : R) : ℕ → List R
  | 0 => []
  | k + 1 => v :: go f (x + 1) (v + f (x + 1)) k

private theorem walk {R : Type} [AddCommMonoid R] (f : ℕ → R) (x k : ℕ) :
    go f x (pref f x) k = (List.range' x k).map (pref f) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [go, List.range'_succ, List.map_cons,
      show pref f x + f (x + 1) = pref f (x + 1) from (sum_Icc_succ_top (by omega) f).symm,
      ih]

private def cache {R : Type} [AddCommMonoid R] (f : ℕ → R) (bound : ℕ) :=
  (go f 0 0 (bound + 1)).toArray

private theorem atCache {R : Type} [AddCommMonoid R] (f : ℕ → R) {b n : ℕ} (hn : n ≤ b) :
    (cache f b)[n]?.getD 0 = pref f n := by
  have eq : pref f 0 = 0 := by simp [pref]
  unfold cache; rw [← eq, walk];
  simp [List.getElem?_map, List.getElem?_range' (by omega : n < b + 1)]

private def weight (n : ℕ) : ℕ :=
  if Squarefree n then 1 else 0

private def Q (n : ℕ) :=
  ((Icc 1 n).filter Squarefree).card

private theorem sumQ (x : ℕ) : Q x = pref weight x := by rw [Q, pref, card_filter]; rfl

private theorem squareQ (x : ℕ) : (Q x : ℤ) = ∑ n ∈ Icc 1 x, (moebius n) ^ 2 := by
  rw [sumQ, pref, Nat.cast_sum]; apply sum_congr rfl; intro n _; rw [moebius_sq];
  unfold weight; split_ifs <;> rfl

private def data (n : ℕ) :=
  if n ≤ 2000 then (cache weight 2000)[n]?.getD 0 else Q n

private theorem dataQ : data = Q := by
  funext n; unfold data; split_ifs with h
  · exact (atCache _ h).trans (sumQ _).symm
  · rfl

private def pL : ℚ :=
  3141592653589793 / 10 ^ 15

private def pU : ℚ :=
  3141592653589794 / 10 ^ 15

private def aL (n : ℕ) : ℚ :=
  data n - 6 * (n : ℚ) / pL ^ 2

private def aU (n : ℕ) : ℚ :=
  data n - 6 * (n : ℚ) / pU ^ 2

private def rL (n : ℕ) : ℚ :=
  ((n * 10 ^ 16).sqrt : ℚ) / 10 ^ 8

private def rU (n : ℕ) : ℚ :=
  (((n * 10 ^ 16).sqrt : ℚ) + 1) / 10 ^ 8

private def low (n : ℕ) :=
  min (aL n / rL n) (aL n / rU n)

private def high (n : ℕ) :=
  max (aU n / rL n) (aU n / rU n)

private noncomputable def error (n : ℕ) : ℝ :=
  ((Q n : ℝ) - 6 * n / Real.pi ^ 2) / √(n : ℝ)

private theorem enclosure (n : ℕ) (hn : 0 < n) :
    (low n : ℝ) ≤ error n ∧ error n ≤ (high n : ℝ) := by
  have pl : (pL : ℝ) ≤ Real.pi := by norm_num [pL]; linarith only [Real.pi_gt_d20]
  have pu : Real.pi ≤ (pU : ℝ) := by norm_num [pU]; linarith only [Real.pi_lt_d20]
  have ppos : (0 : ℝ) < pL := by norm_num [pL]
  have ar : (aL n : ℝ) ≤ (Q n : ℝ) - 6 * n / Real.pi ^ 2 := by
    unfold aL; push_cast
    rw [dataQ]; apply sub_le_sub_left;
    exact
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ ppos.le pl 2)
  have br : (Q n : ℝ) - 6 * n / Real.pi ^ 2 ≤ (aU n : ℝ) := by
    unfold aU; push_cast
    rw [dataQ]; apply sub_le_sub_left;
    exact
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ Real.pi_pos.le pu 2)
  let s : ℕ := (n * 10 ^ 16).sqrt
  have a : s ^ 2 ≤ n * 10 ^ 16 := Nat.sqrt_le' _
  have b : n * 10 ^ 16 < (s + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have ar' : (s : ℝ) ^ 2 ≤ (n : ℝ) * 10 ^ 16 := by exact_mod_cast a
  have br' : (n : ℝ) * 10 ^ 16 < ((s : ℝ) + 1) ^ 2 := by exact_mod_cast b
  have lo : (rL n : ℝ) ≤ √(n : ℝ) := by
    unfold rL; push_cast; change (s : ℝ) / 10 ^ 8 ≤ _
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n), Real.sqrt_nonneg (n : ℝ),
      (Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have hi : √(n : ℝ) ≤ (rU n : ℝ) := by
    unfold rU; push_cast
    change _ ≤ ((s : ℝ) + 1) / 10 ^ 8;
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n), Real.sqrt_nonneg (n : ℝ),
      (Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have sp : 0 < s := Nat.sqrt_pos.mpr (by positivity)
  have lt : (0 : ℝ) < rL n := by unfold rL; push_cast; change 0 < (s : ℝ) / 10 ^ 8; positivity
  have sq : 0 < √(n : ℝ) := lt.trans_le lo
  have negbound {a b c : ℝ} (h : a ≤ 0) (hb : 0 < b) (hc : b ≤ c) : a / b ≤ a / c := by
    have e := div_le_div_of_nonneg_left (neg_nonneg.mpr h) hb hc;
    simpa only [neg_div, neg_le_neg_iff] using e
  unfold low high error; push_cast; constructor
  · apply le_trans _ (div_le_div_of_nonneg_right ar sq.le);
    rcases le_or_gt (0 : ℝ) (aL n : ℝ) with p | p
    · exact le_trans (min_le_right _ _) (div_le_div_of_nonneg_left p sq hi)
    · exact le_trans (min_le_left _ _) (negbound p.le lt lo)
  · apply le_trans (div_le_div_of_nonneg_right br sq.le);
    rcases le_or_gt (0 : ℝ) (aU n : ℝ) with p | p
    · exact le_trans (div_le_div_of_nonneg_left p lt lo) (le_max_left _ _)
    · exact le_trans (negbound p.le sq hi) (le_max_right _ _)

private theorem checks :
    (∀ n ∈ Icc 50 2000, (n ≠ 115 → high n < low 115) ∧ (n ≠ 380 → high 380 < low n)) ∧
      287993 / 10 ^ 6 < low 115 ∧
        high 115 < 287994 / 10 ^ 6 ∧
          -103229 / 10 ^ 6 < low 380 ∧ high 380 < -103228 / 10 ^ 6 :=
  by decide +kernel

private def ns : Fin 7 → ℕ :=
  ![50, 100, 115, 380, 500, 1000, 2000]

private def counts : Fin 7 → ℕ :=
  ![31, 61, 73, 229, 306, 608, 1215]

private theorem values (i : Fin 7) : Q (ns i) = counts i := by
  rw [← dataQ]
  exact (by decide +kernel : ∀ j : Fin 7, data (ns j) = counts j) i

private theorem ranks (n : ℕ) (hn : n ∈ Icc 50 2000) :
    (n ≠ 115 → error n < error 115) ∧ (n ≠ 380 → error 380 < error n) := by
  have b := enclosure n (by have := (mem_Icc.mp hn).1; omega); have e := checks.1 n hn
  exact
    ⟨fun h ↦
      lt_of_le_of_lt b.2
        (lt_of_lt_of_le (Rat.cast_lt.mpr (e.1 h)) (enclosure 115 (by decide)).1),
      fun h ↦
      lt_of_le_of_lt (enclosure 380 (by decide)).2
        (lt_of_lt_of_le (Rat.cast_lt.mpr (e.2 h)) b.1)⟩

private theorem intervals :
    287993 / 10 ^ 6 < error 115 ∧
      error 115 < 287994 / 10 ^ 6 ∧
        -103229 / 10 ^ 6 < error 380 ∧ error 380 < -103228 / 10 ^ 6 := by
  obtain ⟨_, a, b, c, d⟩ := checks; have a' := (Rat.cast_lt (K := ℝ)).mpr a;
  have b' := (Rat.cast_lt (K := ℝ)).mpr b; have c' := (Rat.cast_lt (K := ℝ)).mpr c;
  have d' := (Rat.cast_lt (K := ℝ)).mpr d
  push_cast at a' b' c' d'; have u := enclosure 115 (by
  decide)
  have l := enclosure 380 (by decide)
  exact ⟨a'.trans_le u.1, lt_of_le_of_lt u.2 b', c'.trans_le l.1, lt_of_le_of_lt l.2 d'⟩

/-- **Extrema of the scaled squarefree discrepancy through two thousand**

Let $Q(N)=\#\{1\le d\le N:d\text{ squarefree}\}=\sum_{d\le N}\mu(d)^2$ and
$E(N)=(Q(N)-6N/\pi^2)/\sqrt N$. On integer endpoints $50\le N\le2000$, the unique maximum
is at 115 and the unique minimum at 380. Their strict bounds are $0.287993<E(115)<0.287994$
and $-0.103229<E(380)<-0.103228$. At $50,100,115,380,500,1000,2000$ the counts are
$31,61,73,229,306,608,1215$. The bounds use the actual real numbers $\pi$ and $\sqrt N$;
rational upper and lower bounds separate the two extremizers from all competing endpoints.

Source: Olivier Ramaré and Sebastian Zuniga-Alterman, [From explicit estimates for the primes to explicit estimates for the Möbius function – II](https://arxiv.org/pdf/2408.05969#page=3),
§2, Lemma 2.1, p. 3. Only this finite interval is compared here. -/
public theorem extrema_of_the_scaled_squarefree_discrepancy_through_two_thousand :
    let Q (n : ℕ) := ((Icc 1 n).filter Squarefree).card
    let E (n : ℕ) := ((Q n : ℝ) - 6 * n / Real.pi ^ 2) / √(n : ℝ)
    (∀ n, (Q n : ℤ) = ∑ k ∈ Icc 1 n, (moebius k) ^ 2) ∧
      (∀ n ∈ Icc 50 2000, (n ≠ 115 → E n < E 115) ∧ (n ≠ 380 → E 380 < E n)) ∧
        (∀ i : Fin 7,
            Q (![50, 100, 115, 380, 500, 1000, 2000] i) =
              ![31, 61, 73, 229, 306, 608, 1215] i) ∧
          287993 / 10 ^ 6 < E 115 ∧
            E 115 < 287994 / 10 ^ 6 ∧ -103229 / 10 ^ 6 < E 380 ∧ E 380 < -103228 / 10 ^ 6 :=
  by intro q e; exact ⟨squareQ, ranks, values, intervals⟩

end MetaMathlibExt
