/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Compression.LZ78
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt

/-!
# The LZ78 phrase-count bound

Let `A` be an alphabet with `k ≥ 2` letters and let
`ε_n = 2 (1 + log_k log_k (k n)) / log_k n`, which depends only on `n` and `k` and tends to `0`.
A parsing of a word of length `n` into `c` pairwise distinct phrases has
`c ≤ n / ((1 - ε_n) log_k n)` whenever `(1 - ε_n) log_k n > 0`, which holds for all large `n`.
The phrases of the LZ78 parse, whose last phrase may repeat an earlier one, obey the same bound.
A periodic sequence has `O(√n)` LZ78 phrases.

The sources state the phrase-count bound with a strict inequality; the theorems below prove
the `≤` form (the proof gives `<` under the positivity hypothesis).

* `LZ78.mul_length_le_of_nodup`: a list of `c` pairwise distinct words of total length `n` has
  `m c ≤ n + 2 k ^ m` for every `m`, because at most `k ^ j` distinct words have length `j`;
* `LZ78.mul_length_parse_le`: the same inequality for the `c` phrases of the LZ78 parse of a word
  of length `n`;
* `LZ78.phraseCountEps`, `LZ78.tendsto_phraseCountEps` and
  `LZ78.eventually_one_sub_phraseCountEps_mul_logb_pos`: the sequence `ε_n`, its limit `0`, and
  the positivity of `(1 - ε_n) log_k n` for all large `n`;
* `LZ78.length_le_div_of_nodup` and `LZ78.length_parse_le_div`: the bound
  `c ≤ n / ((1 - ε_n) log_k n)` for distinct phrases and for the LZ78 parse;
* `LZ78.length_parse_le_of_periodic`: if `s` has period `p > 0`, the LZ78 parse of
  `s 0, …, s (n - 1)` has at most `√(2 p n) + 1` phrases.

Logarithms are `Real.logb k`. For `k ≤ 1`, `Real.logb k` is identically `0`, so
`LZ78.phraseCountEps k` is identically `0` and the positivity hypotheses never hold.

Sources: J. Ziv and A. Lempel, Compression of individual sequences via variable-rate coding,
IEEE Trans. Inform. Theory 24(5) (1978), 530–536, Section II, inequality (6) (the phrase-count
bound, from Lempel and Ziv 1976, Theorem 2) and the incremental parsing in the proof of
Theorem 2; E. Estevez-Rams, R. Lora Serrano, B. Aragón Fernández and I. Brito Reyes, On the
non-randomness of maximum Lempel Ziv complexity sequences of finite size, Chaos 23 (2013),
023118, arXiv:1311.0546, Section II, equations (1) and (2) (the explicit `ε_n` of Lempel and
Ziv, and the remark that the bound is meaningful only for `ε_n < 1`).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Cslib.Algorithms.Lean

set_option autoImplicit false

universe u

/-- **Lempel–Ziv correction term.** For an alphabet size $k$ and a length $n$,
$$\varepsilon_n = \frac{2 \, (1 + \log_k \log_k (k n))}{\log_k n},$$
with logarithms `Real.logb k`. It depends only on $k$ and $n$ and tends to $0$
(`LZ78.tendsto_phraseCountEps`). With Mathlib's conventions its value is $0$ when
$\log_k n = 0$, that is, when $n \le 1$ or $k \le 1$. -/
noncomputable def LZ78.phraseCountEps (k n : ℕ) : ℝ :=
  2 * (1 + Real.logb k (Real.logb k (k * n))) / Real.logb k n

/-- Weighted count with a cover: if `ws` has pairwise distinct entries and every entry shorter
than `m` lies in the finite set `S`, then `m · |ws| ≤ |ws.flatten| + ∑_{w ∈ S} (m - |w|)`. -/
private theorem LZ78.mul_length_le_add_sum_of_cover {A : Type u} {ws : List (List A)}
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
private theorem LZ78.sum_range_sub_mul_pow_le {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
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
private theorem LZ78.mul_length_add_le_of_nodup {A : Type u} [Fintype A]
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
    have h1 := LZ78.mul_length_le_add_sum_of_cover hws (m + 1) _ hS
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
      have h2 := LZ78.sum_range_sub_mul_pow_le (k := Fintype.card A) hA (m + 1)
      exact le_trans hle h2
    omega

/-- The analytic step: if `m c ≤ n + 2 k ^ m` for every `m` and `k ≥ 2`, then
`(1 - ε_n) log_k n · c ≤ n`. -/
private theorem LZ78.mul_le_of_forall_mul_le {k c n : ℕ} (hk : 2 ≤ k)
    (h : ∀ m : ℕ, m * c ≤ n + 2 * k ^ m) :
    (1 - LZ78.phraseCountEps k n) * Real.logb k n * c ≤ n := by
  have hb : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hk)
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hLnonneg : (0 : ℝ) ≤ Real.logb (k : ℝ) (n : ℝ) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · exact Real.logb_nonneg hb (by exact_mod_cast (by omega : 1 ≤ n))
  set L := Real.logb (k : ℝ) (n : ℝ) with hLdef
  by_cases hDle : (1 - LZ78.phraseCountEps k n) * L ≤ 0
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hDle (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · have hDpos : (0 : ℝ) < (1 - LZ78.phraseCountEps k n) * L := lt_of_not_ge hDle
    have hLne : L ≠ 0 := by rintro h0; rw [h0, mul_zero] at hDpos; exact lt_irrefl _ hDpos
    have hLpos : (0 : ℝ) < L := lt_of_le_of_ne hLnonneg (Ne.symm hLne)
    have hnne : (n : ℝ) ≠ 0 := by rintro h; simp [hLdef, h] at hLne
    have hnpos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hnne)
    have h1Lpos : (0 : ℝ) < 1 + L := by linarith
    have hmul : Real.logb (k : ℝ) ((k : ℝ) * (n : ℝ)) = 1 + L := by
      rw [Real.logb_mul (ne_of_gt hkpos) hnne, Real.logb_self_eq_one hb]
    have hEps : LZ78.phraseCountEps k n = 2 * (1 + Real.logb (k : ℝ) (1 + L)) / L := by
      simp only [LZ78.phraseCountEps]; rw [hmul, ← hLdef]
    have hD_eq : (1 - LZ78.phraseCountEps k n) * L = L - 2 - 2 * Real.logb (k : ℝ) (1 + L) := by
      rw [hEps]; field_simp; ring
    have hTnonneg : (0 : ℝ) ≤ L - 2 * Real.logb (k : ℝ) (1 + L) := by linarith
    set T := L - 2 * Real.logb (k : ℝ) (1 + L) with hTdef
    set m := ⌊T⌋₊ with hmdef
    set D := (1 - LZ78.phraseCountEps k n) * L with hDdef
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
    exact le_of_lt (lt_of_mul_lt_mul_left hDMulLt (le_of_lt hmpos))

/-- A phrase of the LZ78 parse of `s 0, …, s (n - 1)`, for `s` of period `p > 0`, is a window
`s o, …, s (o + |w| - 1)` that starts at some `o < p`. -/
private theorem LZ78.exists_window_of_mem_parse {A : Type u} [DecidableEq A] {s : ℕ → A}
    {p : ℕ} (hs : Function.Periodic s p) (hp : 0 < p) {n : ℕ} {w : List A}
    (hw : w ∈ LZ78.parse ((List.range n).map s)) :
    ∃ o < p, w = (List.range w.length).map (fun t => s (o + t)) := by
  have hinf : w <:+: (LZ78.parse ((List.range n).map s)).flatten :=
    List.infix_of_mem_flatten hw
  rw [LZ78.flatten_parse] at hinf
  obtain ⟨a, b, hab⟩ := hinf
  have hxlen : ((List.range n).map s).length = n := by simp
  have hlen : a.length + w.length + b.length = n := by
    have h := congrArg List.length hab
    rw [hxlen, List.length_append, List.length_append] at h
    exact h
  have hkle : a.length + w.length ≤ n := by omega
  have hle : w.length ≤ n - a.length := by omega
  have hkn : a.length ≤ n := by omega
  have hdrop : ((List.range n).map s).drop a.length = w ++ b := by
    rw [← hab, List.append_assoc]
    exact List.drop_left
  have hsplit :
      List.range n =
        List.range a.length ++ List.range' a.length (n - a.length) := by
    conv_lhs => rw [← Nat.add_sub_of_le hkn]
    rw [List.range_add, List.range'_eq_map_range]
  have hlenr : (List.range a.length).length = a.length :=
    List.length_range
  have hdropR : (List.range n).drop (List.range a.length).length
      = List.range' a.length (n - a.length) := by
    rw [hsplit, List.drop_left]
  have hdropR2 : (List.range n).drop a.length
      = List.range' a.length (n - a.length) := by
    have h := hdropR
    rwa [hlenr] at h
  have hdt : ((List.range n).drop a.length).take w.length
      = List.range' a.length w.length := by
    rw [hdropR2, List.range'_eq_map_range, ← List.map_take,
      List.take_range, Nat.min_eq_left hle, List.range'_eq_map_range]
  have hwin : w = (List.range w.length).map (fun t => s (a.length + t)) := by
    calc w = (w ++ b).take w.length := List.take_left.symm
      _ = (((List.range n).map s).drop a.length).take w.length := by
          rw [hdrop]
      _ = ((((List.range n).drop a.length).take w.length).map s) := by
          rw [← List.map_drop, ← List.map_take]
      _ = ((List.range' a.length w.length).map s) := by rw [hdt]
      _ = ((List.range w.length).map (fun t => s (a.length + t))) := by
          rw [List.range'_eq_map_range, List.map_map,
            show (s ∘ fun x => a.length + x)
              = (fun t => s (a.length + t)) from rfl]
  have hper : ∀ x, s (x + (a.length / p) * p) = s x := fun x => by
    have h' := (hs.nat_mul (a.length / p)) x
    simpa using h'
  have heq : ∀ t, a.length + t
      = (a.length % p + t) + (a.length / p) * p := fun t => by
    conv_lhs => rw [← Nat.div_add_mod a.length p]
    ring
  refine ⟨a.length % p, Nat.mod_lt _ hp, ?_⟩
  conv_lhs => rw [hwin]
  have hfun : (fun t => s (a.length + t))
      = (fun t => s (a.length % p + t)) := by
    funext t
    rw [heq t]
    exact hper _
  rw [hfun]

/-- Counting step for a periodic sequence: for `s` of period `p > 0` and every `m`, the LZ78
parse `P` of `s 0, …, s (n - 1)` has `2 m |P| ≤ 2 n + 2 m + p m (m - 1)`. -/
private theorem LZ78.two_mul_length_parse_le_of_periodic {A : Type u} [DecidableEq A]
    {s : ℕ → A} {p : ℕ} (hs : Function.Periodic s p) (hp : 0 < p) (n m : ℕ) :
    2 * m * (LZ78.parse ((List.range n).map s)).length ≤ 2 * n + 2 * m + p * m * (m - 1) := by
  have H' : ∀ k, 2 * ∑ j ∈ Finset.Ico 1 (k + 1), (k + 1 - j)
      = (k + 1) * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Ico_succ_top (show 1 ≤ k + 1 from by omega)]
      have hrewrite : ∑ j ∈ Finset.Ico 1 (k + 1), (k + 1 + 1 - j)
          = ∑ j ∈ Finset.Ico 1 (k + 1), ((k + 1 - j) + 1) :=
        Finset.sum_congr rfl (fun j hj => by
          simp only [Finset.mem_Ico] at hj
          omega)
      rw [hrewrite, Finset.sum_add_distrib]
      have hcard : ∑ _j ∈ Finset.Ico 1 (k + 1), 1 = k := by
        simp [Nat.card_Ico]
      have hlast : k + 1 + 1 - (k + 1) = 1 := by omega
      rw [hcard, hlast]
      have e : 2 * ((∑ j ∈ Finset.Ico 1 (k + 1), (k + 1 - j)) + k + 1)
          = (2 * ∑ j ∈ Finset.Ico 1 (k + 1), (k + 1 - j)) + 2 * k + 2 := by
        ring
      rw [e, ih]
      ring
  have hI : ∀ m, 2 * ∑ j ∈ Finset.Ico 1 m, (m - j) = m * (m - 1) := by
    intro m
    cases m with
    | zero => simp
    | succ k =>
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]
      exact H' k
  set P : List (List A) := LZ78.parse ((List.range n).map s) with hP
  have hxlen : ((List.range n).map s).length = n := by simp
  have hflat : P.flatten = (List.range n).map s := by
    rw [hP, LZ78.flatten_parse]
  have hflatlen : P.flatten.length = n := by rw [hflat, hxlen]
  set T : Finset (ℕ × ℕ) := Finset.range p ×ˢ Finset.Ico 1 m with hT
  set S : Finset (List A) := Finset.image
    (fun q : ℕ × ℕ => (List.range q.2).map (fun t => s (q.1 + t))) T
    with hS_def
  have hS : ∀ w ∈ P.dropLast, w.length < m → w ∈ S := by
    intro w hw hwm
    have hwP : w ∈ P := List.mem_of_mem_dropLast hw
    rw [hP] at hwP
    obtain ⟨o, ho, hweq⟩ := LZ78.exists_window_of_mem_parse hs hp hwP
    have hne : w ≠ [] := LZ78.ne_nil_of_mem_parse hwP
    have hlen1 : 1 ≤ w.length := by
      have hpos := List.length_pos_of_ne_nil hne
      omega
    rw [hweq, hS_def]
    apply Finset.mem_image.mpr
    refine ⟨(o, w.length), ?_, rfl⟩
    rw [hT, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
    exact ⟨ho, hlen1, hwm⟩
  have hnodup : P.dropLast.Nodup := by
    rw [hP]
    exact LZ78.nodup_dropLast_parse _
  have h1 : m * P.dropLast.length
      ≤ P.dropLast.flatten.length + ∑ w ∈ S, (m - w.length) :=
    LZ78.mul_length_le_add_sum_of_cover hnodup m S hS
  have hF : P.dropLast.flatten.length ≤ n := by
    have htake : P.dropLast = P.take (P.length - 1) :=
      List.dropLast_eq_take
    have hsplit := List.take_append_drop (P.length - 1) P
    have hflen : P.flatten.length
        = (P.take (P.length - 1)).flatten.length
          + (P.drop (P.length - 1)).flatten.length := by
      calc P.flatten.length
          = ((P.take (P.length - 1)
            ++ P.drop (P.length - 1)).flatten).length := by rw [hsplit]
        _ = _ := by rw [List.flatten_append, List.length_append]
    rw [htake]
    omega
  have hlenF : ∀ q : ℕ × ℕ,
      ((List.range q.2).map (fun t => s (q.1 + t))).length = q.2 := fun q => by
    simp
  have hsum_le : ∑ w ∈ S, (m - w.length)
      ≤ p * ∑ j ∈ Finset.Ico 1 m, (m - j) := by
    rw [hS_def]
    have hnn : ∀ u ∈ Finset.image
        (fun q : ℕ × ℕ => (List.range q.2).map (fun t => s (q.1 + t))) T,
        0 ≤ m - u.length := fun u _ => Nat.zero_le _
    calc ∑ w ∈ Finset.image (fun q : ℕ × ℕ =>
            (List.range q.2).map (fun t => s (q.1 + t))) T, (m - w.length)
          ≤ ∑ q ∈ T, (m - (((List.range q.2).map
            (fun t => s (q.1 + t))).length)) :=
            Finset.sum_image_le_of_nonneg hnn
        _ = ∑ q ∈ T, (m - q.2) :=
            Finset.sum_congr rfl
              (fun q _ => congrArg (fun y => m - y) (hlenF q))
        _ = p * ∑ j ∈ Finset.Ico 1 m, (m - j) := by
            rw [hT, Finset.sum_product]
            change ∑ _o ∈ Finset.range p, ∑ j ∈ Finset.Ico 1 m, (m - j)
              = p * ∑ j ∈ Finset.Ico 1 m, (m - j)
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              Nat.cast_id]
  have hPD : P.length ≤ P.dropLast.length + 1 := by
    have h : P.dropLast.length = P.length - 1 := List.length_dropLast
    omega
  calc 2 * m * P.length
      = 2 * (m * P.length) := by ring
    _ ≤ 2 * (m * (P.dropLast.length + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hPD)
    _ = 2 * (m * P.dropLast.length) + 2 * m := by ring
    _ ≤ 2 * (P.dropLast.flatten.length + ∑ w ∈ S, (m - w.length)) + 2 * m :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) le_rfl
    _ ≤ 2 * (n + p * ∑ j ∈ Finset.Ico 1 m, (m - j)) + 2 * m :=
        Nat.add_le_add
          (Nat.mul_le_mul_left _ (Nat.add_le_add hF hsum_le)) le_rfl
    _ = 2 * n + 2 * m + p * (2 * ∑ j ∈ Finset.Ico 1 m, (m - j)) := by ring
    _ = 2 * n + 2 * m + p * (m * (m - 1)) := by rw [hI m]
    _ = 2 * n + 2 * m + p * m * (m - 1) := by ring

/-- **Distinct-parsing inequality.** Let $A$ be a finite alphabet with $k \ge 2$ letters
(hypothesis `hA`) and let `ws` be a list of $c$ pairwise distinct words over $A$ (hypothesis
`hws`; the empty word may be one of them) of total length $n$. Then for every $m$,
$$m c \le n + 2 k^m.$$
At most $k^j$ distinct words have length $j$, and $\sum_{j < m} (m - j) k^j \le 2 k^m$. -/
theorem LZ78.mul_length_le_of_nodup {A : Type u} [Fintype A] (hA : 2 ≤ Fintype.card A)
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
    have h3 := LZ78.mul_length_add_le_of_nodup hA hnod hne m
    rw [hlen, mul_add, mul_one, hflat]
    exact h3
  · have hne : ∀ w ∈ ws, w ≠ [] := by
      intro w hw heq
      exact hmem (heq ▸ hw)
    have h3 := LZ78.mul_length_add_le_of_nodup hA hws hne m
    omega

/-- **Distinct-parsing inequality for the LZ78 parse.** Let $A$ be a finite alphabet with
$k \ge 2$ letters (hypothesis `hA`) and let $x$ be a word over $A$ of length $n$ whose LZ78 parse
has $c$ phrases. Then for every $m$,
$$m c \le n + 2 k^m.$$
The phrases other than the last are pairwise distinct and nonempty; the last one, which may
repeat an earlier phrase, is paid for by the unused empty word. -/
theorem LZ78.mul_length_parse_le {A : Type u} [Fintype A] [DecidableEq A]
    (hA : 2 ≤ Fintype.card A) (x : List A) (m : ℕ) :
    m * (LZ78.parse x).length ≤ x.length + 2 * Fintype.card A ^ m := by
  by_cases hnil : LZ78.parse x = []
  · have hx : x = [] := by
      have h := LZ78.flatten_parse x
      rw [hnil] at h
      simpa using h.symm
    rw [hnil, hx]
    simp
  · have hne_dl : ∀ w ∈ (LZ78.parse x).dropLast, w ≠ [] := by
      intro w hw
      exact LZ78.ne_nil_of_mem_parse (List.mem_of_mem_dropLast hw)
    have h3 := LZ78.mul_length_add_le_of_nodup hA (LZ78.nodup_dropLast_parse x) hne_dl m
    have happ : (LZ78.parse x).dropLast ++ [(LZ78.parse x).getLast hnil] = LZ78.parse x :=
      List.dropLast_append_getLast hnil
    have hlen : (LZ78.parse x).length = (LZ78.parse x).dropLast.length + 1 := by
      have h := congrArg List.length happ
      rw [List.length_append, List.length_singleton] at h
      exact h.symm
    rw [hlen, mul_add, mul_one]
    have hflatlen : ((LZ78.parse x).dropLast.flatten).length ≤ x.length := by
      have h := congrArg List.length (LZ78.flatten_parse x)
      rw [← happ] at h
      rw [List.flatten_append, List.length_append] at h
      omega
    omega

/-- **The Lempel–Ziv correction term tends to zero.** For every alphabet size $k$,
$\varepsilon_n = 2 (1 + \log_k \log_k (k n)) / \log_k n \to 0$ as $n \to \infty$. For $k \le 1$
the sequence is identically $0$. -/
theorem LZ78.tendsto_phraseCountEps (k : ℕ) :
    Tendsto (LZ78.phraseCountEps k) atTop (𝓝 0) := by
  by_cases hk : 2 ≤ k
  · have hb : (1 : ℝ) < (k : ℝ) := by
      have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hkne : (k : ℝ) ≠ 0 := by positivity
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
        Real.logb (k : ℝ) (n : ℝ)) =ᶠ[atTop] (LZ78.phraseCountEps k) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnne : (n : ℝ) ≠ 0 := by
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        positivity
      have hmul2 : Real.logb (k : ℝ) ((k : ℝ) * (n : ℝ)) =
          1 + Real.logb (k : ℝ) (n : ℝ) := by
        rw [Real.logb_mul hkne hnne, Real.logb_self_eq_one hb]
      simp only [LZ78.phraseCountEps]
      rw [hmul2]
    exact Filter.Tendsto.congr' heq1 hcomp1
  · have hk01 : k = 0 ∨ k = 1 := by omega
    have heq : LZ78.phraseCountEps k = fun _ => 0 := by
      rcases hk01 with rfl | rfl
      · funext n
        simp [LZ78.phraseCountEps]
      · funext n
        simp [LZ78.phraseCountEps]
    rw [heq]
    exact tendsto_const_nhds

/-- **The phrase-count bound applies for all large lengths.** For an alphabet size $k \ge 2$
(hypothesis `hk`), $(1 - \varepsilon_n) \log_k n > 0$ for all sufficiently large $n$. -/
theorem LZ78.eventually_one_sub_phraseCountEps_mul_logb_pos {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ n in atTop, 0 < (1 - LZ78.phraseCountEps k n) * Real.logb k n := by
  have hb : (1 : ℝ) < (k : ℝ) := by
    have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hTend := LZ78.tendsto_phraseCountEps k
  have heps : ∀ᶠ n in atTop, LZ78.phraseCountEps k n < 1 :=
    hTend.eventually (gt_mem_nhds zero_lt_one)
  have hlogTop : Tendsto (fun n : ℕ => Real.logb (k : ℝ) (n : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop hb).comp tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < Real.logb (k : ℝ) (n : ℝ) :=
    hlogTop.eventually (eventually_gt_atTop 0)
  filter_upwards [heps, hlog] with n hn1 hn2
  have hpos : (0 : ℝ) < 1 - LZ78.phraseCountEps k n := by linarith
  exact mul_pos hpos hn2

/-- From the counting bound at every `m` (hypothesis `h`) and positivity of
`(1 - ε_n) log_k n` (hypothesis `hpos`), with `ε_n = LZ78.phraseCountEps k n`:
`c ≤ n / ((1 - ε_n) log_k n)`. -/
private theorem LZ78.length_le_div_of_forall_mul_le {k c n : ℕ}
    (h : ∀ m : ℕ, m * c ≤ n + 2 * k ^ m)
    (hpos : 0 < (1 - LZ78.phraseCountEps k n) * Real.logb k n) :
    (c : ℝ) ≤ n / ((1 - LZ78.phraseCountEps k n) * Real.logb k n) := by
  have hk : 2 ≤ k := by
    by_contra hlt
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> simp_all
  have hmul := LZ78.mul_le_of_forall_mul_le hk h
  rw [le_div_iff₀ hpos, mul_comm (c : ℝ)]
  exact hmul

/-- **Distinct-phrase counting lemma.** Let $A$ be a finite alphabet with $k$ letters and let
`ws` be a list of $c$ pairwise distinct words over $A$ (hypothesis `hws`) of total length $n$,
for instance a parsing of a word of length $n$ into distinct phrases. If
$(1 - \varepsilon_n) \log_k n > 0$ (hypothesis `hpos`), then
$$c \le \frac{n}{(1 - \varepsilon_n) \log_k n},
\qquad \varepsilon_n = \frac{2 \, (1 + \log_k \log_k (k n))}{\log_k n}.$$
The hypothesis `hpos` forces $k \ge 2$ and, when $k \ge 2$, holds for all large $n$
(`LZ78.eventually_one_sub_phraseCountEps_mul_logb_pos`). -/
theorem LZ78.length_le_div_of_nodup {A : Type u} [Fintype A] {ws : List (List A)}
    (hws : ws.Nodup)
    (hpos : 0 < (1 - LZ78.phraseCountEps (Fintype.card A) ws.flatten.length) *
      Real.logb (Fintype.card A) ws.flatten.length) :
    (ws.length : ℝ) ≤ ws.flatten.length /
      ((1 - LZ78.phraseCountEps (Fintype.card A) ws.flatten.length) *
        Real.logb (Fintype.card A) ws.flatten.length) := by
  have hk : 2 ≤ Fintype.card A := by
    by_contra hlt
    have hk01 : Fintype.card A = 0 ∨ Fintype.card A = 1 := by omega
    rcases hk01 with h0 | h1 <;> simp_all
  exact LZ78.length_le_div_of_forall_mul_le (LZ78.mul_length_le_of_nodup hk hws) hpos

/-- **LZ78 phrase-count bound.** Let $A$ be a finite alphabet with $k$ letters and let $x$ be a
word over $A$ of length $n$ whose LZ78 parse has $c$ phrases. If
$(1 - \varepsilon_n) \log_k n > 0$ (hypothesis `hpos`), then
$$c \le \frac{n}{(1 - \varepsilon_n) \log_k n},
\qquad \varepsilon_n = \frac{2 \, (1 + \log_k \log_k (k n))}{\log_k n}.$$
The hypothesis `hpos` forces $k \ge 2$ and, when $k \ge 2$, holds for all large $n$
(`LZ78.eventually_one_sub_phraseCountEps_mul_logb_pos`). -/
theorem LZ78.length_parse_le_div {A : Type u} [Fintype A] [DecidableEq A] (x : List A)
    (hpos : 0 < (1 - LZ78.phraseCountEps (Fintype.card A) x.length) *
      Real.logb (Fintype.card A) x.length) :
    ((LZ78.parse x).length : ℝ) ≤ x.length /
      ((1 - LZ78.phraseCountEps (Fintype.card A) x.length) *
        Real.logb (Fintype.card A) x.length) := by
  have hk : 2 ≤ Fintype.card A := by
    by_contra hlt
    have hk01 : Fintype.card A = 0 ∨ Fintype.card A = 1 := by omega
    rcases hk01 with h0 | h1 <;> simp_all
  exact LZ78.length_le_div_of_forall_mul_le (LZ78.mul_length_parse_le hk x) hpos

/-- **A periodic sequence has `O(√n)` LZ78 phrases.** Let $s : ℕ → A$ have period $p$
(hypothesis `hs`, $s(i + p) = s(i)$ for every $i$) with $p > 0$ (hypothesis `hp`). For every
$n$, the LZ78 parse of $s(0) s(1) \dots s(n - 1)$ has at most $\sqrt{2 p n} + 1$ phrases.
At most $p$ distinct phrases have each length, and only the last phrase can repeat. -/
theorem LZ78.length_parse_le_of_periodic {A : Type u} [DecidableEq A] {s : ℕ → A} {p : ℕ}
    (hs : Function.Periodic s p) (hp : 0 < p) (n : ℕ) :
    ((LZ78.parse ((List.range n).map s)).length : ℝ) ≤ Real.sqrt (2 * p * n) + 1 := by
  set P : List (List A) := LZ78.parse ((List.range n).map s) with hP
  by_cases hn : n = 0
  · subst hn
    have h2 := LZ78.two_mul_length_parse_le_of_periodic hs hp 0 1
    rw [← hP] at h2
    simp only [mul_one, mul_zero, zero_add, add_zero, Nat.sub_self] at h2
    have hP1 : P.length ≤ 1 := by omega
    calc ((P.length : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hP1
      _ ≤ Real.sqrt (2 * (p : ℝ) * (((0 : ℕ)) : ℝ)) + 1 := by
          have hnn := Real.sqrt_nonneg (2 * (p : ℝ) * (((0 : ℕ)) : ℝ))
          linarith
  · have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn'
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hp' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hp0 : (p : ℝ) ≠ 0 := ne_of_gt hp'
    set t : ℝ := Real.sqrt (2 * (n : ℝ) / (p : ℝ)) with ht
    set k : ℕ := ⌊t⌋₊ with hk
    have harg_pos : (0 : ℝ) < 2 * (n : ℝ) / (p : ℝ) :=
      div_pos (mul_pos (by norm_num) hnR) hp'
    have htpos : (0 : ℝ) < t := by
      rw [ht]
      exact Real.sqrt_pos_of_pos harg_pos
    have htnn : (0 : ℝ) ≤ t := htpos.le
    have htne : t ≠ 0 := ne_of_gt htpos
    have hk_le : ((k : ℕ) : ℝ) ≤ t := Nat.floor_le htnn
    have hK : t < ((k : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one t
    have hKle : t ≤ ((k : ℕ) : ℝ) + 1 := hK.le
    have hKpos : (0 : ℝ) < ((k : ℕ) : ℝ) + 1 := by positivity
    have hKne : (((k : ℕ) : ℝ) + 1) ≠ 0 := ne_of_gt hKpos
    have ht2 : t * t = 2 * (n : ℝ) / (p : ℝ) := by
      rw [ht, ← pow_two, Real.sq_sqrt harg_pos.le]
    have h2 := LZ78.two_mul_length_parse_le_of_periodic hs hp n (k + 1)
    rw [Nat.add_sub_cancel, ← hP] at h2
    have h2R : 2 * (((k : ℕ) : ℝ) + 1) * ((P.length : ℕ) : ℝ)
        ≤ 2 * (n : ℝ) + 2 * (((k : ℕ) : ℝ) + 1)
          + (p : ℝ) * (((k : ℕ) : ℝ) + 1) * ((k : ℕ) : ℝ) := by
      exact_mod_cast h2
    have hexpand : 2 * (((k : ℕ) : ℝ) + 1)
          * ((n : ℝ) / (((k : ℕ) : ℝ) + 1) + 1 + (p : ℝ) * ((k : ℕ) : ℝ) / 2)
        = 2 * (n : ℝ) + 2 * (((k : ℕ) : ℝ) + 1)
          + (p : ℝ) * (((k : ℕ) : ℝ) + 1) * ((k : ℕ) : ℝ) := by
      field_simp
    have hC : (0 : ℝ) < 2 * (((k : ℕ) : ℝ) + 1) := by positivity
    have hle : 2 * (((k : ℕ) : ℝ) + 1) * ((P.length : ℕ) : ℝ)
        ≤ 2 * (((k : ℕ) : ℝ) + 1)
          * ((n : ℝ) / (((k : ℕ) : ℝ) + 1) + 1 + (p : ℝ) * ((k : ℕ) : ℝ) / 2) := by
      rw [hexpand]
      exact h2R
    have hdiv : ((P.length : ℕ) : ℝ)
        ≤ (n : ℝ) / (((k : ℕ) : ℝ) + 1) + 1 + (p : ℝ) * ((k : ℕ) : ℝ) / 2 :=
      le_of_mul_le_mul_left hle hC
    have hSt : Real.sqrt (2 * (p : ℝ) * (n : ℝ)) = (p : ℝ) * t := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity)
        (mul_nonneg (Nat.cast_nonneg p) htnn)]
      rw [show ((p : ℝ) * t) * ((p : ℝ) * t)
        = (p : ℝ) * (p : ℝ) * (t * t) from by ring, ht2]
      field_simp
    have hnt : (n : ℝ) / t = ((p : ℝ) * t) / 2 := by
      rw [div_eq_div_iff htne (by norm_num)]
      rw [show ((p : ℝ) * t) * t = (p : ℝ) * (t * t) from by ring, ht2]
      field_simp
    have hntS : (n : ℝ) / t = Real.sqrt (2 * (p : ℝ) * (n : ℝ)) / 2 := by
      rw [hnt, hSt]
    have H1' : (n : ℝ) / (((k : ℕ) : ℝ) + 1) ≤ (n : ℝ) / t := by
      gcongr
    have hpk : (p : ℝ) * ((k : ℕ) : ℝ) ≤ (p : ℝ) * t :=
      mul_le_mul_of_nonneg_left hk_le (Nat.cast_nonneg p)
    linarith

end Cslib.Algorithms.Lean
