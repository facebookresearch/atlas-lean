/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.DavenportSchinzel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Destutter

/-!
# An upper bound for Davenport–Schinzel sequences of order three

The extremal length $\lambda_3(n)$ of order-three Davenport–Schinzel sequences over $n$ symbols is
at most $2n(1 + \log_2 n)$.

## Main results

* `extremalLength_three_le`: $\lambda_3(n) \le 2n(1 + \log_2 n)$ for every $n \ge 1$.

## Implementation notes

The proof is the source's: delete a least frequent symbol $a$, which occurs at most $L / k$ times
in a sequence of length $L$ over $k$ symbols. Removing its occurrences joins equal neighbors only
around the first and the last occurrence of $a$: a pair $b, a, b$ at any other occurrence gives
the alternation $a, b, a, b, a$. So at most two more entries go, and what remains is a sequence of
order three over the other $k - 1$ symbols. Thus $L (k - 1) / k \le M + 2$ for the bound $M$ over
$k - 1$ symbols, that is $L / k \le M / (k - 1) + 2 / (k - 1)$.

* The induction runs over lists of any type whose entries lie in a finite set of $k$ symbols, so
  that deleting a symbol needs no renumbering; `extremalLength_three_le` applies it to `Fin n`.
* The source adds up the increments $2 / (k - 1)$ to $1 + 2 H_{n - 1}$, with the harmonic number
  $H_m = \sum_{i = 1}^m 1 / i$. Here each increment is compared with that of $2 (1 + \log_2 k)$
  instead: $1 / (k - 1) \le \log_2 k - \log_2 (k - 1)$, since $x \le \log_2 (1 + x)$ for
  $0 \le x \le 1$ by the concavity of the logarithm.
* Equal neighbors are joined by Mathlib's `List.destutter`, which drops each entry equal to the
  next one, and counted by `adjEqCount`.

## References

* *Computational Geometry*, ETH Zürich lecture notes, autumn 2013, Chapter 12, as posted by the
  course (the version read): Definition 12.1 (p. 136) and Lemma 12.5 (p. 137) with its proof
  (pp. 137–138).
  <https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%2012.pdf>
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry.DavenportSchinzel

/-! ### Joining equal neighbors -/

-- The number of positions whose entry equals the next one.
private def adjEqCount {α : Type*} [DecidableEq α] : List α → ℕ
  | x :: y :: l => (if x = y then 1 else 0) + adjEqCount (y :: l)
  | _ => 0

-- Dropping each entry equal to the next one removes as many entries as there are such positions.
private theorem length_destutter {α : Type*} [DecidableEq α] :
    ∀ l : List α, l.length = (l.destutter (· ≠ ·)).length + adjEqCount l
  | [] => rfl
  | [x] => by simp [adjEqCount]
  | x :: y :: l => by
    have ih := length_destutter (y :: l)
    rw [List.destutter_cons_cons, adjEqCount, ← List.destutter_cons', ← List.destutter_cons']
    by_cases h : x = y
    · subst h
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, List.length_cons] at ih ⊢
      omega
    · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte, List.length_cons] at ih ⊢
      omega

private theorem adjEqCount_eq_zero {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.IsChain (· ≠ ·) → adjEqCount l = 0
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: l, h => by
    have h' := List.isChain_cons_cons.1 h
    simp [adjEqCount, h'.1, adjEqCount_eq_zero h'.2]

private theorem adjEqCount_append_le {α : Type*} [DecidableEq α] :
    ∀ l₁ l₂ : List α, adjEqCount (l₁ ++ l₂) ≤ adjEqCount l₁ + adjEqCount l₂ + 1
  | [], l₂ => by simp [adjEqCount]
  | [x], [] => by simp [adjEqCount]
  | [x], y :: l₂ => by
    simp only [List.singleton_append, adjEqCount]
    split_ifs <;> omega
  | x :: y :: l₁, l₂ => by
    have ih := adjEqCount_append_le (y :: l₁) l₂
    simp only [List.cons_append, adjEqCount] at ih ⊢
    omega

/-! ### Deleting a symbol -/

-- A list containing `x` splits at the last occurrence of `x`.
private theorem exists_split_last_mem {α : Type*} {x : α} {l : List α} (h : x ∈ l) :
    ∃ u v, l = u ++ x :: v ∧ x ∉ v := by
  obtain ⟨p, q, hpq, hp⟩ := List.eq_append_cons_of_mem (List.mem_reverse.2 h)
  refine ⟨q.reverse, p.reverse, ?_, by simpa using hp⟩
  rw [← List.reverse_reverse l, hpq]
  simp

-- Between two occurrences of `a`, deleting `a` joins no equal neighbors: a pair `x, a, x` there
-- would give the alternation `a, x, a, x, a`.
private theorem isChain_filter_between {α : Type*} [DecidableEq α] (a : α) :
    ∀ (k : ℕ) (m : List α), m.length ≤ k → (a :: (m ++ [a])).IsChain (· ≠ ·) →
      (∀ x, x ≠ a → ¬ [a, x, a, x, a].Sublist (a :: (m ++ [a]))) →
      (m.filter (· ≠ a)).IsChain (· ≠ ·)
  | k, m, hk, hc, hab => by
    by_cases ham : a ∈ m
    · obtain ⟨p, q, rfl, hap⟩ := List.eq_append_cons_of_mem ham
      cases k with
      | zero => simp at hk
      | succ k =>
        -- `a` is not followed by `a`, so `p` and `q` are nonempty and `q` starts with another
        -- symbol
        cases q with
        | nil =>
          have h := hc.infix (⟨a :: p, [], by simp⟩ : [a, a].IsInfix (a :: (p ++ [a] ++ [a])))
          simp at h
        | cons y q =>
          have hya : y ≠ a := by
            have h := hc.infix
              (⟨a :: p, q ++ [a], by simp⟩ : [a, y].IsInfix (a :: (p ++ a :: y :: q ++ [a])))
            simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at h
            exact Ne.symm h
          have hinf : (a :: (y :: q ++ [a])).IsInfix (a :: (p ++ a :: y :: q ++ [a])) :=
            ⟨a :: p, [], by simp⟩
          have ih := isChain_filter_between a k (y :: q)
            (by simp only [List.length_append, List.length_cons] at hk ⊢; omega)
            (hc.infix hinf) fun x hx h => hab x hx (h.trans hinf.sublist)
          have hfp : p.filter (· ≠ a) = p := List.filter_eq_self.2 fun x hx => by
            simpa using fun h : x = a => hap (h ▸ hx)
          have hfy : (y :: q).filter (· ≠ a) = y :: q.filter (· ≠ a) := by
            simp [hya]
          rw [List.filter_append, hfp, List.filter_cons_of_neg (by simp), hfy]
          rw [hfy] at ih
          refine List.isChain_append.2 ⟨hc.infix ⟨[a], a :: y :: q ++ [a], by simp⟩, ih,
            fun x hx z hz hxz => ?_⟩
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
          subst hz
          subst hxz
          have hxp : x ∈ p := List.mem_of_mem_getLast? hx
          refine hab x (fun h => hap (h ▸ hxp)) ?_
          refine List.Sublist.cons_cons a ?_
          have h1 : [x].Sublist p := List.singleton_sublist.2 hxp
          have h2 : [a, x, a].Sublist (a :: x :: q ++ [a]) :=
            (((List.sublist_append_right q [a]).cons_cons x).cons_cons a)
          simpa using h1.append h2
    · rw [List.filter_eq_self.2 fun x hx => by simpa using fun h : x = a => ham (h ▸ hx)]
      exact hc.infix ⟨[a], [a], by simp⟩

-- Deleting every occurrence of `a` from an order-three sequence, and then each entry equal to
-- the next one, removes at most two entries besides the occurrences of `a`.
private theorem exists_delete_three {α : Type*} [DecidableEq α] {xs : List α}
    (hc : xs.IsChain (· ≠ ·)) (hab : ∀ a b, a ≠ b → ¬ [a, b, a, b, a].Sublist xs) (a : α) :
    ∃ ys : List α, ys.Sublist xs ∧ ys.IsChain (· ≠ ·) ∧ a ∉ ys ∧
      xs.length ≤ ys.length + xs.count a + 2 := by
  set f := xs.filter (· ≠ a) with hf
  refine ⟨f.destutter (· ≠ ·), (List.destutter_sublist _ f).trans List.filter_sublist,
    List.isChain_destutter _ f, fun h => ?_, ?_⟩
  · have := List.mem_filter.1 ((List.destutter_sublist _ f).subset h)
    simp at this
  · have hlen : xs.length = f.length + xs.count a := by
      rw [List.length_eq_countP_add_countP (fun x => decide (x ≠ a)), hf,
        List.countP_eq_length_filter, List.count_eq_countP]
      congr 1
      exact List.countP_congr fun x _ => by simp
    have hadj : adjEqCount f ≤ 2 := by
      by_cases ha : a ∈ xs
      · obtain ⟨u, w, rfl, hau⟩ := List.eq_append_cons_of_mem ha
        have hcu : u.IsChain (· ≠ ·) := hc.infix (List.prefix_append u (a :: w)).isInfix
        have hfu : u.filter (· ≠ a) = u := List.filter_eq_self.2 fun x hx => by
          simpa using fun h : x = a => hau (h ▸ hx)
        by_cases haw : a ∈ w
        · obtain ⟨m, v, rfl, hav⟩ := exists_split_last_mem haw
          have hcv : v.IsChain (· ≠ ·) := hc.infix ⟨u ++ a :: m ++ [a], [], by simp⟩
          have hfv : v.filter (· ≠ a) = v := List.filter_eq_self.2 fun x hx => by
            simpa using fun h : x = a => hav (h ▸ hx)
          have hinf : (a :: (m ++ [a])).IsInfix (u ++ a :: (m ++ a :: v)) := ⟨u, v, by simp⟩
          have hcm := isChain_filter_between a _ m le_rfl (hc.infix hinf)
            fun x hx h => hab a x (Ne.symm hx) (h.trans hinf.sublist)
          have hff : f = u ++ (m.filter (· ≠ a) ++ v) := by
            rw [hf, List.filter_append, hfu, List.filter_cons_of_neg (by simp),
              List.filter_append, List.filter_cons_of_neg (by simp), hfv]
          rw [hff]
          have h1 := adjEqCount_append_le u (m.filter (· ≠ a) ++ v)
          have h2 := adjEqCount_append_le (m.filter (· ≠ a)) v
          rw [adjEqCount_eq_zero hcu] at h1
          rw [adjEqCount_eq_zero hcm, adjEqCount_eq_zero hcv] at h2
          omega
        · have hcw : w.IsChain (· ≠ ·) := hc.infix ⟨u ++ [a], [], by simp⟩
          have hfw : w.filter (· ≠ a) = w := List.filter_eq_self.2 fun x hx => by
            simpa using fun h : x = a => haw (h ▸ hx)
          have hff : f = u ++ w := by
            rw [hf, List.filter_append, hfu, List.filter_cons_of_neg (by simp), hfw]
          rw [hff]
          have h1 := adjEqCount_append_le u w
          rw [adjEqCount_eq_zero hcu, adjEqCount_eq_zero hcw] at h1
          omega
      · have hff : f = xs := List.filter_eq_self.2 fun x hx => by
          simpa using fun h : x = a => ha (h ▸ hx)
        rw [hff, adjEqCount_eq_zero hc]
        omega
    have := length_destutter f
    omega

/-! ### The bound -/

-- `x ≤ log₂ (1 + x)` for `0 ≤ x ≤ 1`, by the concavity of the logarithm.
private theorem le_logb_one_add {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x ≤ Real.logb 2 (1 + x) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (sub_nonneg.2 h1) h0 (by ring : (1 - x) + x = 1)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one] at h
  rw [show (1 - x) + x * 2 = 1 + x by ring] at h
  rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
  linarith

-- `log₂ (k - 1) + 1 / (k - 1) ≤ log₂ k` for `k ≥ 2`.
private theorem logb_add_inv_le {k : ℝ} (hk : 2 ≤ k) :
    Real.logb 2 (k - 1) + 1 / (k - 1) ≤ Real.logb 2 k := by
  have hk1 : 0 < k - 1 := by linarith
  have h := le_logb_one_add (x := 1 / (k - 1)) (by positivity)
    (by rw [div_le_one hk1]; linarith)
  have heq : 1 + 1 / (k - 1) = k / (k - 1) := by field_simp; ring
  rw [heq, Real.logb_div (by linarith) hk1.ne'] at h
  linarith

-- An order-three sequence whose entries lie in a set of `k + 1` symbols has at most
-- `2 (k + 1) (1 + log₂ (k + 1))` entries.
private theorem length_le_of_mem {α : Type*} :
    ∀ (k : ℕ) (xs : List α) (S : Finset α), S.card = k + 1 → (∀ x ∈ xs, x ∈ S) →
      xs.IsChain (· ≠ ·) → (∀ a b, a ≠ b → ¬ [a, b, a, b, a].Sublist xs) →
      (xs.length : ℝ) ≤ 2 * (k + 1) * (1 + Real.logb 2 (k + 1))
  | 0, xs, S, hS, hmem, hc, _ => by
    obtain ⟨s, rfl⟩ := Finset.card_eq_one.1 hS
    have hlen : xs.length ≤ 1 := by
      match xs, hc, hmem with
      | [], _, _ => simp
      | [_], _, _ => simp
      | x :: y :: _, hc, hmem =>
        have hx := Finset.mem_singleton.1 (hmem x (by simp))
        have hy := Finset.mem_singleton.1 (hmem y (by simp))
        exact absurd (hx.trans hy.symm) (List.isChain_cons_cons.1 hc).1
    have : (xs.length : ℝ) ≤ 1 := by exact_mod_cast hlen
    norm_num
    linarith
  | k + 1, xs, S, hS, hmem, hc, hab => by
    classical
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨a, haS, hmin⟩ := S.exists_min_image (fun x => xs.count x) hne
    obtain ⟨ys, hsub, hcy, hay, hlen⟩ := exists_delete_three hc hab a
    have hcount : (k + 2) * xs.count a ≤ xs.length := by
      have hsum : ∑ x ∈ S, xs.count x = xs.length := by
        have := Multiset.sum_count_eq_card (s := S) (m := (xs : Multiset α))
          fun x hx => hmem x (by simpa using hx)
        simpa using this
      have hle := Finset.card_nsmul_le_sum S (fun x => xs.count x) (xs.count a) hmin
      rw [hS, smul_eq_mul, hsum] at hle
      exact hle
    have ih := length_le_of_mem k ys (S.erase a) (by rw [Finset.card_erase_of_mem haS, hS]; rfl)
      (fun x hx => Finset.mem_erase.2 ⟨fun h => hay (h ▸ hx), hmem x (hsub.subset hx)⟩) hcy
      fun b c hbc h => hab b c hbc (h.trans hsub)
    -- The real arithmetic: `(K - 1) L ≤ K (T + 2) ≤ 2 K (K - 1) (1 + log₂ K)` with `K = k + 2`.
    set K : ℝ := (k : ℝ) + 2 with hK
    set L : ℝ := (xs.length : ℝ) with hL
    set T : ℝ := (ys.length : ℝ) with hT
    set c : ℝ := (xs.count a : ℝ) with hc'
    have hKc : K * c ≤ L := by
      rw [hK, hc', hL]
      exact_mod_cast hcount
    have hLT : L ≤ T + c + 2 := by
      rw [hL, hT, hc']
      exact_mod_cast hlen
    have hih : T ≤ 2 * (K - 1) * (1 + Real.logb 2 (K - 1)) := by
      rw [hT, show K - 1 = (k : ℝ) + 1 by rw [hK]; ring]
      exact ih
    have hlog := logb_add_inv_le (k := K) (by rw [hK]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
    have hK1 : 0 < K - 1 := by rw [hK]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have hK0 : 0 ≤ K := by linarith
    have hlog' : (K - 1) * Real.logb 2 (K - 1) + 1 ≤ (K - 1) * Real.logb 2 K := by
      have := mul_le_mul_of_nonneg_left hlog hK1.le
      rw [mul_add, mul_one_div_cancel hK1.ne'] at this
      exact this
    have step1 : (K - 1) * L ≤ K * (T + 2) := by nlinarith
    have step2 : K * (T + 2) ≤ (K - 1) * (2 * K * (1 + Real.logb 2 K)) := by nlinarith
    have hfinal : L ≤ 2 * K * (1 + Real.logb 2 K) :=
      le_of_mul_le_mul_left (step1.trans step2) hK1
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = K := by rw [hK]; push_cast; ring
    rw [hcast]
    exact hfinal

/-- **Upper bound for Davenport–Schinzel sequences of order three.** For an alphabet of $n \ge 1$
symbols, an order-$3$ Davenport–Schinzel sequence is a finite sequence of symbols in which no two
consecutive entries are equal and no two distinct symbols $a$ and $b$ alternate as
$a, b, a, b, a$ along a subsequence; $\lambda_3(n)$ is the greatest length of such a sequence. For
every $n \ge 1$, $\lambda_3(n) \le 2n(1 + \log_2 n)$.

Source: *Computational Geometry*, lecture notes, ETH Zürich, autumn 2013, Chapter 12, as posted by
the course (the version read): the bound on $\lambda_3(n)$ in Lemma 12.5 (p. 137), with its proof
(pp. 137–138), and the sequences and $\lambda_s(n)$ of Definition 12.1 (p. 136); stated there for
every $n$, as $\lambda_3(n) \le 2n(1 + \log n)$. -/
theorem extremalLength_three_le {n : ℕ} (hn : 1 ≤ n) :
    (extremalLength n 3 : ℝ) ≤ 2 * n * (1 + Real.logb 2 n) := by
  obtain ⟨⟨xs, hxs, hxl⟩, -⟩ := isGreatest_extremalLength hn (by omega : 1 ≤ 3)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hab : ∀ a b, a ≠ b → ¬ [a, b, a, b, a].Sublist xs := fun a b hne h =>
    hxs.2.2.2 a b hne (by simpa using h)
  have h := length_le_of_mem k xs Finset.univ (by simp) (fun x _ => Finset.mem_univ x)
    hxs.2.2.1 hab
  rw [← hxl]
  push_cast
  exact h

end Cslib.Algorithms.Lean.Geometry.DavenportSchinzel
