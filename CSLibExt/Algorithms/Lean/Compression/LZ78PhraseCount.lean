/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Compression.LZ78
public import MathlibExt.InformationTheory.DistinctParsing
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt

/-!
# The LZ78 phrase-count bound

The generic distinct-parsing bound, with the correction term
`ε_n = 2 (1 + log_k log_k (k n)) / log_k n`, is in
`MathlibExt.InformationTheory.DistinctParsing`. This module applies it to the LZ78 parse:
the phrases of the LZ78 parse, whose last phrase may repeat an earlier one, obey the same
strict bound `c < n / ((1 - ε_n) log_k n)` whenever `(1 - ε_n) log_k n > 0`, and a periodic
sequence has `O(√n)` LZ78 phrases.

* `LZ78.mul_length_parse_le`: the `c` phrases of the LZ78 parse of a word of length `n`
  satisfy `m c ≤ n + 2 k ^ m` for every `m`;
* `LZ78.length_parse_lt_div`: the strict bound `c < n / ((1 - ε_n) log_k n)` for the LZ78
  parse, with `ε_n` the generic correction term;
* `LZ78.length_parse_le_of_periodic`: if `s` has period `p > 0`, the LZ78 parse of
  `s 0, …, s (n - 1)` has at most `√(2 p n) + 1` phrases.

Sources: J. Ziv and A. Lempel, Compression of individual sequences via variable-rate coding,
IEEE Trans. Inform. Theory 24(5) (1978), 530–536, Section II, inequality (6) (the phrase-count
bound, from Lempel and Ziv 1976, Theorem 2) and the incremental parsing in the proof of
Theorem 2; E. Estevez-Rams, R. Lora Serrano, B. Aragón Fernández and I. Brito Reyes, On the
non-randomness of maximum Lempel Ziv complexity sequences of finite size, Chaos 23 (2013),
023118, arXiv:1311.0546, Section II, equations (1) and (2) (the explicit `ε_n` of Lempel and
Ziv, and the remark that the bound is meaningful only for `ε_n < 1`).
-/

@[expose] public section

open Filter MathlibExt.InformationTheory
open scoped Topology

namespace Cslib.Algorithms.Lean

set_option autoImplicit false

universe u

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
    DistinctParsing.mul_length_le_add_sum_of_cover hnodup m S hS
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
    have hmem : ([]) ∉ (LZ78.parse x).dropLast := by
      intro hmem
      exact hne_dl [] hmem rfl
    have hnodup : ([] :: (LZ78.parse x).dropLast).Nodup :=
      List.nodup_cons.mpr ⟨hmem, LZ78.nodup_dropLast_parse x⟩
    have h3 := DistinctParsing.mul_length_le_of_nodup hA hnodup m
    have happ : (LZ78.parse x).dropLast ++ [(LZ78.parse x).getLast hnil]
        = LZ78.parse x :=
      List.dropLast_append_getLast hnil
    have hlen1 : ([] :: (LZ78.parse x).dropLast).length
        = (LZ78.parse x).dropLast.length + 1 := rfl
    have hlen2 : (LZ78.parse x).length
        = (LZ78.parse x).dropLast.length + 1 := by
      have h := congrArg List.length happ
      rw [List.length_append, List.length_singleton] at h
      exact h.symm
    have hlen : ([] :: (LZ78.parse x).dropLast).length
        = (LZ78.parse x).length := by
      rw [hlen1, hlen2]
    have hflat_eq : ([] :: (LZ78.parse x).dropLast).flatten.length
        = ((LZ78.parse x).dropLast.flatten).length := by simp
    have hflatlen : ((LZ78.parse x).dropLast.flatten).length ≤ x.length := by
      have h := congrArg List.length (LZ78.flatten_parse x)
      rw [← happ] at h
      rw [List.flatten_append, List.length_append] at h
      omega
    rw [hlen, hflat_eq] at h3
    omega

/-- **LZ78 phrase-count bound.** Let $A$ be a finite alphabet with $k$ letters and let $x$ be a
word over $A$ of length $n$ whose LZ78 parse has $c$ phrases. If
$(1 - \varepsilon_n) \log_k n > 0$ (hypothesis `hpos`), then
$$c < \frac{n}{(1 - \varepsilon_n) \log_k n},
\qquad \varepsilon_n = \frac{2 \, (1 + \log_k \log_k (k n))}{\log_k n}.$$
The hypothesis `hpos` forces $k \ge 2$ and, when $k \ge 2$, holds for all large $n$
(`DistinctParsing.eventually_one_sub_phraseCountEps_mul_logb_pos`). -/
theorem LZ78.length_parse_lt_div {A : Type u} [Fintype A] [DecidableEq A] (x : List A)
    (hpos : 0 < (1 - DistinctParsing.phraseCountEps (Fintype.card A) x.length) *
      Real.logb (Fintype.card A) x.length) :
    ((LZ78.parse x).length : ℝ) < x.length /
      ((1 - DistinctParsing.phraseCountEps (Fintype.card A) x.length) *
        Real.logb (Fintype.card A) x.length) := by
  have hk : 2 ≤ Fintype.card A := by
    by_contra hlt
    have hlt2 : Fintype.card A < 2 := not_le.mp hlt
    have h01 : Fintype.card A = 0 ∨ Fintype.card A = 1 := by omega
    rcases h01 with h0 | h1
    · simp only [h0, Nat.cast_zero, Real.logb_zero_left, mul_zero,
        lt_self_iff_false] at hpos
    · simp only [h1, Nat.cast_one, Real.logb_one_left, mul_zero,
        lt_self_iff_false] at hpos
  exact DistinctParsing.length_lt_div_of_forall_mul_le
    (fun m => LZ78.mul_length_parse_le hk x m) hpos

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
