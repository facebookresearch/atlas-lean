/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt

/-!
# Distinct parsings and the Lempel–Ziv phrase-count bound

Let `A` be an alphabet with `k ≥ 2` letters and let
`ε_n = 2 (1 + log_k log_k (k n)) / log_k n`, which depends only on `n` and `k` and tends to `0`.
A parsing of a word of length `n` into `c` pairwise distinct phrases has
`c < n / ((1 - ε_n) log_k n)` whenever `(1 - ε_n) log_k n > 0`, which holds for all large `n`.

* `mul_length_le_add_sum_of_cover`: if every entry of a list of pairwise distinct words that
  is shorter than `m` lies in a finite set `S`, then `m` times the number of words is at most
  the total length plus the sum of the shortfalls over `S`;
* `mul_length_le_of_nodup`: a list of `c` pairwise distinct words of total length `n` has
  `m c ≤ n + 2 k ^ m` for every `m`, because at most `k ^ j` distinct words have length `j`;
* `phraseCountEps`, `tendsto_phraseCountEps` and
  `eventually_one_sub_phraseCountEps_mul_logb_pos`: the sequence `ε_n`, its limit `0`, and
  the positivity of `(1 - ε_n) log_k n` for all large `n`;
* `length_lt_div_of_forall_mul_le` and `length_lt_div_of_nodup`: the strict bound
  `c < n / ((1 - ε_n) log_k n)`, first from the counting inequality at every `m`, then for
  every list of pairwise distinct words.

Logarithms are `Real.logb k`. For `k ≤ 1`, `Real.logb k` is identically `0`, so
`phraseCountEps k` is identically `0` and the positivity hypotheses never hold.

Sources: J. Ziv and A. Lempel, Compression of individual sequences via variable-rate coding,
IEEE Trans. Inform. Theory 24(5) (1978), 530–536, Section II, inequality (6) (the phrase-count
bound, from Lempel and Ziv 1976, Theorem 2); E. Estevez-Rams, R. Lora Serrano,
B. Aragón Fernández and I. Brito Reyes, On the non-randomness of maximum Lempel Ziv complexity
sequences of finite size, Chaos 23 (2013), 023118, arXiv:1311.0546, Section II, equations (1)
and (2) (the explicit `ε_n` of Lempel and Ziv, and the remark that the bound is meaningful
only for `ε_n < 1`).
-/

@[expose] public section

open Filter
open scoped Topology

namespace MathlibExt.InformationTheory.DistinctParsing

set_option autoImplicit false

universe u

/-- **Lempel–Ziv correction term.** For an alphabet size $k$ and a length $n$,
$$\varepsilon_n = \frac{2 \, (1 + \log_k \log_k (k n))}{\log_k n},$$
with logarithms `Real.logb k`. It depends only on $k$ and $n$ and tends to $0$
(`tendsto_phraseCountEps`). With Mathlib's conventions its value is $0$ when
$\log_k n = 0$, that is, when $n \le 1$ or $k \le 1$. -/
noncomputable def phraseCountEps (k n : ℕ) : ℝ :=
  2 * (1 + Real.logb k (Real.logb k (k * n))) / Real.logb k n

/-- **Distinct words with a cover.** If `ws` is a list of pairwise distinct words and every
entry shorter than `m` lies in the finite set `S`, then
`m · |ws| ≤ |ws.flatten| + ∑_{w ∈ S} max(m - |w|, 0)`. -/
theorem mul_length_le_add_sum_of_cover {A : Type u} {ws : List (List A)}
    (hws : ws.Nodup) (m : ℕ) (S : Finset (List A)) (hS : ∀ w ∈ ws, w.length < m → w ∈ S) :
    m * ws.length ≤ ws.flatten.length + ∑ w ∈ S, (m - w.length) := by
  classical
  induction ws generalizing S with
  | nil =>
    simp
  | cons w ws ih =>
    rw [List.nodup_cons] at hws
    obtain ⟨hwmem, hwsnod⟩ := hws
    rw [List.length_cons, List.flatten_cons, List.length_append, mul_add, mul_one]
    by_cases hwm : w.length < m
    · have hwS : w ∈ S := hS w List.mem_cons_self hwm
      have herase : ∑ u ∈ S.erase w, (m - u.length) + (m - w.length)
          = ∑ u ∈ S, (m - u.length) :=
        Finset.sum_erase_add S (fun u => m - u.length) hwS
      have ih' := ih hwsnod (S.erase w) (fun u hu hult => by
        rw [Finset.mem_erase]
        refine ⟨fun heq => hwmem (heq ▸ hu), hS u (List.mem_cons_of_mem w hu) hult⟩)
      omega
    · have ih' := ih hwsnod S (fun u hu hult => hS u (List.mem_cons_of_mem w hu) hult)
      omega

/-- For `k ≥ 2`, `∑_{j < m} (m - j) k ^ j ≤ 2 k ^ m`. -/
private theorem sum_range_sub_mul_pow_le {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    ∑ j ∈ Finset.range m, (m - j) * k ^ j ≤ 2 * k ^ m := by
  have hpow : ∀ t, 2 * k ^ t ≤ k ^ (t + 1) := by
    intro t
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ hk
  have hgeom : ∀ t, ∑ j ∈ Finset.range t, k ^ j ≤ k ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t iht =>
      rw [Finset.sum_range_succ]
      have h2 := hpow t
      omega
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm : m + 1 - m = 1 := by omega
    rw [hm, one_mul]
    have hpt : ∀ j ∈ Finset.range m, (m + 1 - j) * k ^ j = (m - j) * k ^ j + k ^ j := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hmj : m + 1 - j = (m - j) + 1 := by omega
      rw [hmj, add_mul, one_mul]
    have hsplit : ∑ j ∈ Finset.range m, (m + 1 - j) * k ^ j
        = ∑ j ∈ Finset.range m, (m - j) * k ^ j + ∑ j ∈ Finset.range m, k ^ j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hpt
    rw [hsplit]
    have h2 := hpow m
    have hg := hgeom m
    omega

/-- Pairwise distinct nonempty words over an alphabet with at least two letters: for every `m`,
`m · |ws| + m ≤ |ws.flatten| + 2 |A| ^ m`. -/
private theorem mul_length_add_le_of_nodup {A : Type u} [Fintype A]
    (hA : 2 ≤ Fintype.card A) {ws : List (List A)} (hws : ws.Nodup) (hne : ∀ w ∈ ws, w ≠ [])
    (m : ℕ) :
    m * ws.length + m ≤ ws.flatten.length + 2 * Fintype.card A ^ m := by
  classical
  cases m with
  | zero => simp
  | succ m =>
    have hcard : ∀ j, (Finset.image (fun f : Fin j → A => List.ofFn f) Finset.univ).card
        ≤ Fintype.card A ^ j := by
      intro j
      calc (Finset.image (fun f : Fin j → A => List.ofFn f) Finset.univ).card
          ≤ Finset.univ.card := Finset.card_image_le
        _ = Fintype.card (Fin j → A) := Finset.card_univ
        _ = Fintype.card A ^ j := by rw [Fintype.card_fun, Fintype.card_fin]
    have hlen : ∀ (j : ℕ) (w : List A),
        w ∈ Finset.image (fun f : Fin j → A => List.ofFn f) Finset.univ → w.length = j := by
      intro j w hw
      rw [Finset.mem_image] at hw
      obtain ⟨f, -, rfl⟩ := hw
      exact List.length_ofFn
    have hinner : ∀ j ∈ Finset.range (m + 1),
        ∑ w ∈ Finset.image (fun f : Fin j → A => List.ofFn f) Finset.univ, (m + 1 - w.length)
        ≤ (m + 1 - j) * Fintype.card A ^ j := by
      intro j _
      have hconst : ∑ w ∈ Finset.image (fun f : Fin j → A => List.ofFn f) Finset.univ,
          (m + 1 - w.length)
          = ∑ _w ∈ Finset.image (fun f : Fin j → A => List.ofFn f) Finset.univ, (m + 1 - j) :=
        Finset.sum_congr rfl (fun w hw => by rw [hlen j w hw])
      rw [hconst, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      calc (Finset.image (fun f : Fin j → A => List.ofFn f) Finset.univ).card * (m + 1 - j)
          ≤ Fintype.card A ^ j * (m + 1 - j) := Nat.mul_le_mul_right _ (hcard j)
        _ = (m + 1 - j) * Fintype.card A ^ j := mul_comm _ _
    have hdisj : (↑(Finset.range (m + 1)) : Set ℕ).PairwiseDisjoint
        (fun j => Finset.image (fun f : Fin j → A => List.ofFn f) Finset.univ) := by
      intro j _ k _ hjk
      simp only [Function.onFun, Finset.disjoint_left]
      intro w hwj hwk
      rw [Finset.mem_image] at hwj hwk
      obtain ⟨f, -, rfl⟩ := hwj
      obtain ⟨g, -, hfg⟩ := hwk
      have hfj : (List.ofFn f).length = j := List.length_ofFn
      have hfk : (List.ofFn f).length = k := by
        rw [← hfg]
        exact List.length_ofFn
      exact hjk (hfj.symm.trans hfk)
    have hmem : ∀ w : List A, w.length < m + 1 →
        w ∈ (Finset.range (m + 1)).biUnion
          (fun j => Finset.image (fun f : Fin j → A => List.ofFn f) Finset.univ) := by
      intro w hw
      rw [Finset.mem_biUnion]
      refine ⟨w.length, Finset.mem_range.mpr hw, ?_⟩
      rw [Finset.mem_image]
      exact ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩
    have hnil : ([] : List A) ∈ (Finset.range (m + 1)).biUnion
        (fun j => Finset.image (fun f : Fin j → A => List.ofFn f) Finset.univ) := by
      rw [Finset.mem_biUnion]
      refine ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m), ?_⟩
      rw [Finset.mem_image]
      exact ⟨List.get [], Finset.mem_univ _, List.ofFn_get []⟩
    have hS : ∀ w ∈ ws, w.length < m + 1 →
        w ∈ ((Finset.range (m + 1)).biUnion
          (fun j => Finset.image (fun f : Fin j → A => List.ofFn f) Finset.univ)).erase [] := by
      intro w hw hlt
      rw [Finset.mem_erase]
      exact ⟨hne w hw, hmem w hlt⟩
    have h1 := mul_length_le_add_sum_of_cover hws (m + 1) _ hS
    have herase : ∑ w ∈ ((Finset.range (m + 1)).biUnion
          (fun j => Finset.image (fun f : Fin j → A => List.ofFn f) Finset.univ)).erase [],
          (m + 1 - w.length)
        + (m + 1)
        = ∑ w ∈ (Finset.range (m + 1)).biUnion
          (fun j => Finset.image (fun f : Fin j → A => List.ofFn f) Finset.univ),
          (m + 1 - w.length) := by
      have h := Finset.sum_erase_add _ (fun w => m + 1 - w.length) hnil
      simpa using h
    have hbound : ∑ w ∈ (Finset.range (m + 1)).biUnion
          (fun j => Finset.image (fun f : Fin j → A => List.ofFn f) Finset.univ),
          (m + 1 - w.length)
        ≤ 2 * Fintype.card A ^ (m + 1) := by
      rw [Finset.sum_biUnion hdisj]
      have hle : ∑ j ∈ Finset.range (m + 1),
            ∑ w ∈ Finset.image (fun f : Fin j → A => List.ofFn f) Finset.univ, (m + 1 - w.length)
          ≤ ∑ j ∈ Finset.range (m + 1), (m + 1 - j) * Fintype.card A ^ j :=
        Finset.sum_le_sum (fun j hj => hinner j hj)
      have h2 := sum_range_sub_mul_pow_le (k := Fintype.card A) hA (m + 1)
      exact le_trans hle h2
    omega

/-- **Distinct-parsing inequality.** Let $A$ be a finite alphabet with $k \ge 2$ letters
(hypothesis `hA`) and let `ws` be a list of $c$ pairwise distinct words over $A$ (hypothesis
`hws`; the empty word may be one of them) of total length $n$. Then for every $m$,
$$m c \le n + 2 k^m.$$
At most $k^j$ distinct words have length $j$, and $\sum_{j < m} (m - j) k^j \le 2 k^m$. -/
theorem mul_length_le_of_nodup {A : Type u} [Fintype A] (hA : 2 ≤ Fintype.card A)
    {ws : List (List A)} (hws : ws.Nodup) (m : ℕ) :
    m * ws.length ≤ ws.flatten.length + 2 * Fintype.card A ^ m := by
  classical
  by_cases hmem : ([] : List A) ∈ ws
  · have hperm : ws.Perm ([] :: ws.erase []) := List.perm_cons_erase hmem
    have hcons : (([] : List A) :: ws.erase []).Nodup := hperm.nodup_iff.mp hws
    have hnotmem : ([] : List A) ∉ ws.erase [] := (List.nodup_cons.mp hcons).1
    have hnod : (ws.erase []).Nodup := (List.nodup_cons.mp hcons).2
    have hne : ∀ w ∈ ws.erase [], w ≠ [] := by
      intro w hw heq
      exact hnotmem (heq ▸ hw)
    have hlen : ws.length = (ws.erase []).length + 1 := by
      have h := hperm.length_eq
      simpa using h
    have hflat : ws.flatten.length = (ws.erase []).flatten.length := by
      have hmap := hperm.map List.length
      have hsum := List.Perm.sum_eq hmap
      rw [List.length_flatten, List.length_flatten]
      have hcons_sum : ((([] : List A) :: ws.erase []).map List.length).sum
          = ((ws.erase []).map List.length).sum := by simp
      omega
    have h3 := mul_length_add_le_of_nodup hA hnod hne m
    rw [hlen, mul_add, mul_one, hflat]
    exact h3
  · have hne : ∀ w ∈ ws, w ≠ [] := by
      intro w hw heq
      exact hmem (heq ▸ hw)
    have h3 := mul_length_add_le_of_nodup hA hws hne m
    omega

/-- For `k ≥ 2` and `n ≠ 0`, `ε_n = 2 (1 + log_k (1 + log_k n)) / log_k n`, using
`log_k (k n) = 1 + log_k n`. -/
private theorem phraseCountEps_eq {k n : ℕ} (hk : 2 ≤ k) (hn : n ≠ 0) :
    phraseCountEps k n = 2 * (1 + Real.logb k (1 + Real.logb k n)) / Real.logb k n := by
  have hb : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hk)
  unfold phraseCountEps
  rw [Real.logb_mul (by positivity) (by exact_mod_cast hn), Real.logb_self_eq_one hb]

/-- The analytic step: if `m c ≤ n + 2 k ^ m` for every `m`, `k ≥ 2`, and
`(1 - ε_n) log_k n > 0` (hypothesis `hpos`), then `(1 - ε_n) log_k n · c < n`. -/
private theorem mul_lt_of_forall_mul_le {k c n : ℕ} (hk : 2 ≤ k)
    (h : ∀ m : ℕ, m * c ≤ n + 2 * k ^ m)
    (hpos : 0 < (1 - phraseCountEps k n) * Real.logb k n) :
    (1 - phraseCountEps k n) * Real.logb k n * c < n := by
  have hb : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hk)
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hLnonneg : (0 : ℝ) ≤ Real.logb (k : ℝ) (n : ℝ) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · exact Real.logb_nonneg hb (by exact_mod_cast (by omega : 1 ≤ n))
  set L := Real.logb (k : ℝ) (n : ℝ) with hLdef
  have hDpos : (0 : ℝ) < (1 - phraseCountEps k n) * L := hpos
  have hLne : L ≠ 0 := by rintro h0; rw [h0, mul_zero] at hDpos; exact lt_irrefl _ hDpos
  have hLpos : (0 : ℝ) < L := lt_of_le_of_ne hLnonneg (Ne.symm hLne)
  have hnne : (n : ℝ) ≠ 0 := by rintro h; simp [hLdef, h] at hLne
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hnne)
  have h1Lpos : (0 : ℝ) < 1 + L := by linarith
  have hD_eq : (1 - phraseCountEps k n) * L = L - 2 - 2 * Real.logb (k : ℝ) (1 + L) := by
    rw [phraseCountEps_eq hk (Nat.cast_ne_zero.mp hnne), ← hLdef]; field_simp; ring
  have hTnonneg : (0 : ℝ) ≤ L - 2 * Real.logb (k : ℝ) (1 + L) := by linarith
  set T := L - 2 * Real.logb (k : ℝ) (1 + L) with hTdef
  set m := ⌊T⌋₊ with hmdef
  set D := (1 - phraseCountEps k n) * L with hDdef
  have hm_le : (m : ℝ) ≤ T := Nat.floor_le hTnonneg
  have hfloor_lt : T < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_gt : D + 1 < (m : ℝ) := by linarith
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hrpow_L : (k : ℝ) ^ L = (n : ℝ) := by
    rw [hLdef]; exact Real.rpow_logb hkpos (ne_of_gt hb) hnpos
  have hrpow_2log : (k : ℝ) ^ (2 * Real.logb (k : ℝ) (1 + L)) = (1 + L) ^ 2 := by
    rw [mul_comm, Real.rpow_mul (le_of_lt hkpos),
      Real.rpow_logb hkpos (ne_of_gt hb) h1Lpos, Real.rpow_two]
  have hKle : (k : ℝ) ^ m ≤ (n : ℝ) / (1 + L) ^ 2 := by
    have hrpow_le : (k : ℝ) ^ (m : ℝ) ≤ (k : ℝ) ^ T :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt hb) hm_le
    rw [Real.rpow_natCast, hTdef, Real.rpow_sub hkpos, hrpow_L,
      hrpow_2log] at hrpow_le
    exact hrpow_le
  have h1Lge1 : (1 : ℝ) ≤ 1 + L := by linarith
  have hlog_nonneg : (0 : ℝ) ≤ Real.logb (k : ℝ) (1 + L) := Real.logb_nonneg hb h1Lge1
  have h2Dle : D * 2 ≤ (1 + L) ^ 2 := by nlinarith [hD_eq, hlog_nonneg, sq_nonneg (L : ℝ)]
  have hR : (m : ℝ) * (c : ℝ) ≤ (n : ℝ) + 2 * (k : ℝ) ^ m := by exact_mod_cast (h m)
  have hD2Kle : D * (2 * (k : ℝ) ^ m) ≤ (n : ℝ) := by
    calc D * (2 * (k : ℝ) ^ m) = (D * 2) * (k : ℝ) ^ m := by ring
      _ ≤ (D * 2) * ((n : ℝ) / (1 + L) ^ 2) := mul_le_mul_of_nonneg_left hKle (by linarith)
      _ = (n : ℝ) * ((D * 2) / (1 + L) ^ 2) := by ring
      _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (pow_pos h1Lpos 2)).mpr h2Dle) (Nat.cast_nonneg _)
      _ = (n : ℝ) := by ring
  have hDMulLt : D * ((m : ℝ) * (c : ℝ)) < (m : ℝ) * (n : ℝ) := by
    calc D * ((m : ℝ) * (c : ℝ)) ≤ D * ((n : ℝ) + 2 * (k : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left hR (le_of_lt hDpos)
      _ = D * (n : ℝ) + D * (2 * (k : ℝ) ^ m) := by ring
      _ ≤ D * (n : ℝ) + (n : ℝ) := by linarith
      _ = (n : ℝ) * (D + 1) := by ring
      _ < (n : ℝ) * (m : ℝ) := mul_lt_mul_of_pos_left hm_gt hnpos
      _ = (m : ℝ) * (n : ℝ) := by ring
  rw [show D * ((m : ℝ) * (c : ℝ)) = (m : ℝ) * (D * (c : ℝ)) from by ring] at hDMulLt
  exact lt_of_mul_lt_mul_left hDMulLt (le_of_lt hmpos)

/-- **The Lempel–Ziv correction term tends to zero.** For every alphabet size $k$,
$\varepsilon_n = 2 (1 + \log_k \log_k (k n)) / \log_k n \to 0$ as $n \to \infty$. For $k \le 1$
the sequence is identically $0$. -/
theorem tendsto_phraseCountEps (k : ℕ) :
    Tendsto (phraseCountEps k) atTop (𝓝 0) := by
  by_cases hk : 2 ≤ k
  · have hb : (1 : ℝ) < (k : ℝ) := by
      have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hbase : Tendsto (fun x : ℝ => Real.logb (k : ℝ) x ^ 1 / (1 * x + -1))
        atTop (𝓝 0) :=
      Real.tendsto_pow_logb_div_mul_add_atTop 1 (-1) 1 one_ne_zero
    have hadd : Tendsto (fun t : ℝ => 1 + t) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_id
    have hcomp0 : Tendsto ((fun x : ℝ => Real.logb (k : ℝ) x ^ 1 / (1 * x + -1)) ∘
        (fun t : ℝ => 1 + t)) atTop (𝓝 0) := hbase.comp hadd
    have heq0 : (fun t : ℝ => Real.logb (k : ℝ) (1 + t) / t) =ᶠ[atTop]
        ((fun x : ℝ => Real.logb (k : ℝ) x ^ 1 / (1 * x + -1)) ∘
          (fun t : ℝ => 1 + t)) := by
      filter_upwards with t
      simp [Function.comp_apply, pow_one]
    have hlog : Tendsto (fun t : ℝ => Real.logb (k : ℝ) (1 + t) / t) atTop (𝓝 0) :=
      Filter.Tendsto.congr' heq0.symm hcomp0
    have hconst : Tendsto (fun t : ℝ => (2 : ℝ) / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hmul : Tendsto (fun t : ℝ => 2 * (Real.logb (k : ℝ) (1 + t) / t)) atTop
        (𝓝 0) := by
      simpa using hlog.const_mul 2
    have hadd0 : Tendsto (fun t : ℝ => 2 / t + 2 * (Real.logb (k : ℝ) (1 + t) / t))
        atTop (𝓝 0) := by
      simpa using hconst.add hmul
    have heqF : (fun t : ℝ => 2 * (1 + Real.logb (k : ℝ) (1 + t)) / t) =ᶠ[atTop]
        (fun t : ℝ => 2 / t + 2 * (Real.logb (k : ℝ) (1 + t) / t)) := by
      filter_upwards with t
      ring
    have hF : Tendsto (fun t : ℝ => 2 * (1 + Real.logb (k : ℝ) (1 + t)) / t) atTop
        (𝓝 0) :=
      Filter.Tendsto.congr' heqF.symm hadd0
    have hlogTop : Tendsto (fun n : ℕ => Real.logb (k : ℝ) (n : ℝ)) atTop atTop :=
      (Real.tendsto_logb_atTop hb).comp tendsto_natCast_atTop_atTop
    have hcomp1 : Tendsto (fun n : ℕ => 2 *
        (1 + Real.logb (k : ℝ) (1 + Real.logb (k : ℝ) (n : ℝ))) /
        Real.logb (k : ℝ) (n : ℝ)) atTop (𝓝 0) := hF.comp hlogTop
    have heq1 : (fun n : ℕ => 2 *
        (1 + Real.logb (k : ℝ) (1 + Real.logb (k : ℝ) (n : ℝ))) /
        Real.logb (k : ℝ) (n : ℝ)) =ᶠ[atTop] (phraseCountEps k) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (phraseCountEps_eq hk (by omega)).symm
    exact Filter.Tendsto.congr' heq1 hcomp1
  · have hk01 : k = 0 ∨ k = 1 := by omega
    have heq : phraseCountEps k = fun _ => 0 := by
      rcases hk01 with rfl | rfl
      · funext n
        simp [phraseCountEps]
      · funext n
        simp [phraseCountEps]
    rw [heq]
    exact tendsto_const_nhds

/-- **The phrase-count bound applies for all large lengths.** For an alphabet size $k \ge 2$
(hypothesis `hk`), $(1 - \varepsilon_n) \log_k n > 0$ for all sufficiently large $n$. -/
theorem eventually_one_sub_phraseCountEps_mul_logb_pos {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ n in atTop, 0 < (1 - phraseCountEps k n) * Real.logb k n := by
  have hb : (1 : ℝ) < (k : ℝ) := by
    have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hTend := tendsto_phraseCountEps k
  have heps : ∀ᶠ n in atTop, phraseCountEps k n < 1 :=
    hTend.eventually (gt_mem_nhds zero_lt_one)
  have hlogTop : Tendsto (fun n : ℕ => Real.logb (k : ℝ) (n : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop hb).comp tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < Real.logb (k : ℝ) (n : ℝ) :=
    hlogTop.eventually (eventually_gt_atTop 0)
  filter_upwards [heps, hlog] with n hn1 hn2
  have hpos : (0 : ℝ) < 1 - phraseCountEps k n := by linarith
  exact mul_pos hpos hn2

/-- `(1 - ε_n) log_k n > 0` forces `k ≥ 2`, since `Real.logb k` is identically `0` for `k ≤ 1`. -/
private theorem two_le_of_pos_mul_logb {k n : ℕ}
    (hpos : 0 < (1 - phraseCountEps k n) * Real.logb k n) : 2 ≤ k := by
  by_contra hlt
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl <;> simp_all

/-- **Phrase-count bound from the counting inequality.** Let `k`, `c` and `n` be natural
numbers with `m c ≤ n + 2 k ^ m` for every `m` (hypothesis `h`). If
`(1 - ε_n) log_k n > 0` (hypothesis `hpos`), where `ε_n = phraseCountEps k n`, then
`c < n / ((1 - ε_n) log_k n)`. -/
theorem length_lt_div_of_forall_mul_le {k c n : ℕ}
    (h : ∀ m : ℕ, m * c ≤ n + 2 * k ^ m)
    (hpos : 0 < (1 - phraseCountEps k n) * Real.logb k n) :
    (c : ℝ) < n / ((1 - phraseCountEps k n) * Real.logb k n) := by
  have hmul := mul_lt_of_forall_mul_le (two_le_of_pos_mul_logb hpos) h hpos
  rw [lt_div_iff₀ hpos, mul_comm (c : ℝ)]
  exact hmul

/-- **Distinct-phrase counting lemma.** Let $A$ be a finite alphabet with $k$ letters and let
`ws` be a list of $c$ pairwise distinct words over $A$ (hypothesis `hws`) of total length $n$,
for instance a parsing of a word of length $n$ into distinct phrases. If
$(1 - \varepsilon_n) \log_k n > 0$ (hypothesis `hpos`), then
$$c < \frac{n}{(1 - \varepsilon_n) \log_k n},
\qquad \varepsilon_n = \frac{2 \, (1 + \log_k \log_k (k n))}{\log_k n}.$$
The hypothesis `hpos` forces $k \ge 2$ and, when $k \ge 2$, holds for all large $n$
(`eventually_one_sub_phraseCountEps_mul_logb_pos`). -/
theorem length_lt_div_of_nodup {A : Type u} [Fintype A] {ws : List (List A)}
    (hws : ws.Nodup)
    (hpos : 0 < (1 - phraseCountEps (Fintype.card A) ws.flatten.length) *
      Real.logb (Fintype.card A) ws.flatten.length) :
    (ws.length : ℝ) < ws.flatten.length /
      ((1 - phraseCountEps (Fintype.card A) ws.flatten.length) *
        Real.logb (Fintype.card A) ws.flatten.length) := by
  exact length_lt_div_of_forall_mul_le
    (mul_length_le_of_nodup (two_le_of_pos_mul_logb hpos) hws) hpos

end MathlibExt.InformationTheory.DistinctParsing
