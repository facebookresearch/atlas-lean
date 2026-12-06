/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedHofstadterOrder
import MathlibExt.NumberTheory.GeneralizedHofstadterGaloisInsertion
import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofLIterateBasic

/-!
# Letter counts as iterates of generalized Hofstadter functions

For alphabet size $k \ge 1$, a predicate that marks exactly one letter at a fixed offset in each
block of the $j$-fold substitution gives a shifted prefix count equal to $F_k^j$. For each
prefix length $n$, this recovers the count of letters greater than $j$ when $j < k$, and the
count of the letter $i$ in the prefix of length $n+i$ when $1 \le i < k$ and $j = k+i-1$.
The count of the top letter at length $n$ already follows from the two formulas for $L_k(n)$.
For $k \ge 1$, the increments of successive iterates at $n$ also determine the letter $x_k[n]$.

## References

* Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized Hofstadter
  Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
  pp. 1–26, Proposition 4.1 (pp. 11–12), Proposition 4.2 (p. 12), and Proposition 4.4 (p. 13).
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Letouzey/letouzey3.pdf#page=13
* The article's Rocq formalization: Pierre Letouzey,
  *Coq/Rocq proofs about Hofstadter’s function G*,
  `Article1.v`, https://github.com/letouzey/hofstadter_g/blob/main/Article1.v.
* The block decomposition uses `prefix_image_succ` from
  `MathlibExt.NumberTheory.GeneralizedHofstadterOrder`; the offset-zero case corresponds to that
  module's boundary-count argument.
-/

namespace MetaMathlibExt

open Function hofCount_one_succ_le

/-- **Taking a shorter Hofstadter prefix.** For natural numbers $m \le n$ and any alphabet
parameter $k$, the first $m$ letters of the length-$n$ prefix form the length-$m$ prefix. -/
public theorem take_hofPrefix {k m n : ℕ} (h : m ≤ n) :
    (hofPrefix k n).take m = hofPrefix k m := by
  rw [hofPrefix_eq_map, ← List.map_take, List.take_range, Nat.min_eq_left h, hofPrefix_eq_map]

/-- **A fixed marked offset gives an iterated Hofstadter count.** Let $k \ge 1$ and let $x_k$ be
the fixed point starting with $k$ of the substitution $k \mapsto k\,1$, $a \mapsto a+1$ for
$a \ne k$. Suppose each block obtained by applying $j$ iterations of the substitution to a
letter of $x_k$ has exactly one letter satisfying the decidable predicate $P$, always at the
same zero-based offset $d$. Then for every natural $n$, the number of letters satisfying $P$ in
the first $n+d$ letters of $x_k$ is $F_k^j(n)$. -/
public theorem hofstadterF_iterate_eq_hofCount_add_of_blocks {k j d : ℕ} (hk : 1 ≤ k)
    (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ m, ∃ u a v, (hofTauList k)^[j] [hofWord k m] = u ++ a :: v ∧
      u.length = d ∧ P a ∧ ∀ b ∈ u ++ v, ¬ P b) (n : ℕ) :
    (hofstadterF k)^[j] n = hofCount k P (n + d) := by
  have hzero (l : List ℕ) (hl : ∀ b ∈ l, ¬ P b) :
      l.countP (fun b => decide (P b)) = 0 := by
    simpa only [List.countP_eq_zero, decide_eq_true_eq] using hl
  have hfull (m : ℕ) : hofCount k P (imageLength k j m) = m := by
    induction m with
    | zero => rw [image_zero, hofCount_eq_card]; simp
    | succ m ih =>
      obtain ⟨u, a, v, hb, _, ha, hfree⟩ := h m
      have hu := hzero u fun b hb => hfree b (List.mem_append_left _ hb)
      have hv := hzero v fun b hb => hfree b (List.mem_append_right _ hb)
      rw [hofCount_eq_countP, prefix_image_succ, hb, List.countP_append, List.countP_append,
        List.countP_cons, hu, hv, ← hofCount_eq_countP]
      simp [ha, ih]
  have hboundary (m : ℕ) :
      hofCount k P (imageLength k j m + d) = m ∧
      hofCount k P (imageLength k j m + d + 1) = m + 1 := by
    obtain ⟨u, a, v, hb, hd, ha, hfree⟩ := h m
    have hu := hzero u fun b hb => hfree b (List.mem_append_left _ hb)
    have hlen : imageLength k j m + d + 1 ≤ imageLength k j (m + 1) := by
      rw [image_succ, hb]
      simp only [List.length_append, List.length_cons, hd]
      omega
    have heq := prefix_image_succ k j m
    rw [hb, ← List.append_assoc] at heq
    constructor
    · rw [hofCount_eq_countP, ← take_hofPrefix (by omega :
          imageLength k j m + d ≤ imageLength k j (m + 1)), heq,
        ← show (hofPrefix k (imageLength k j m) ++ u).length = imageLength k j m + d by
          rw [List.length_append, prefix_length, hd],
        List.take_left, List.countP_append, hu, ← hofCount_eq_countP, hfull, Nat.add_zero]
    · have htake : (hofPrefix k (imageLength k j m + d + 1)) =
          (hofPrefix k (imageLength k j m) ++ u) ++ [a] := by
        rw [← take_hofPrefix hlen, heq, ← List.singleton_append, ← List.append_assoc,
          ← show ((hofPrefix k (imageLength k j m) ++ u) ++ [a]).length =
            imageLength k j m + d + 1 by simp [prefix_length, hd, Nat.add_assoc], List.take_left]
      rw [hofCount_eq_countP, htake, List.countP_append, List.countP_append, hu,
        ← hofCount_eq_countP, hfull]
      simp [ha]
  have hle (m : ℕ) : hofCount k P (n + d) ≤ m ↔ n ≤ imageLength k j m := by
    constructor
    · intro hc
      by_contra! hh
      have hmono := count_mono k P
        (show imageLength k j m + d + 1 ≤ n + d by omega)
      rw [(hboundary m).2] at hmono
      omega
    · intro hh
      exact (count_mono k P (Nat.add_le_add_right hh d)).trans_eq (hboundary m).1
  have hL (m : ℕ) : (hofL k)^[j] m = imageLength k j m := by
    rw [(hofL_iterate_basic hk j).1, iterate_prefix, prefix_length]
  have hgc := (hofstadterF_hofL_galoisInsertion hk j).1
  apply le_antisymm
  · exact (hgc _ _).mpr <| (hL _).symm ▸ (hle _).mp le_rfl
  · exact (hle _).mpr <| (hL _) ▸ hgc.le_u_l n

private theorem exists_unique_above_in_block {k j a : ℕ} (ha : 1 ≤ a) (hak : a ≤ k)
    (hj : j < k) :
    ∃ b v, (hofTauList k)^[j] [a] = b :: v ∧ j < b ∧ ∀ c ∈ v, ¬ j < c := by
  by_cases h : a + j ≤ k
  · exact ⟨a + j, [], MetaMathlibExt.iterate_before_top j h, by omega, by simp⟩
  · refine ⟨k, _, iterate_letter hak hj.le (by omega), hj, ?_⟩
    intro c hc
    have hc' := List.mem_range'_1.mp hc
    omega

private theorem no_mark_in_lower_letter_block {k i : ℕ} (hi : i < k) (w : List ℕ)
    (hw : ∀ a ∈ w, 1 ≤ a ∧ a < k) : ∀ b ∈ (hofTauList k)^[i] w, b ≠ i := by
  induction w with
  | nil =>
    rw [show ([] : List ℕ) = hofPrefix k 0 by simp [hofPrefix_eq_map], iterate_prefix,
      image_zero, hofPrefix_eq_map]
    simp
  | cons a w ih =>
    have ha := hw a (List.mem_cons_self ..)
    have htail := ih fun a ha => hw a (List.mem_cons_of_mem _ ha)
    rw [← List.singleton_append, iterate_append]
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · by_cases h : a + i ≤ k
      · rw [MetaMathlibExt.iterate_before_top i h, List.mem_singleton] at hb
        omega
      · rw [iterate_letter ha.2.le hi.le (by omega)] at hb
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · have hlt := (List.mem_range'_1.mp hb).2
          omega
    · exact htail b hb

private theorem exists_unique_at_offset_in_block {k i a : ℕ} (hk : 1 ≤ k) (hi : 1 ≤ i)
    (hik : i < k) (ha : 1 ≤ a) (hak : a ≤ k) :
    ∃ u v, (hofTauList k)^[k + i - 1] [a] = u ++ i :: v ∧
      u.length = i ∧ ∀ b ∈ u ++ v, b ≠ i := by
  have h₀ : (hofTauList k)^[k - 1] [a] = k :: List.range' 1 (a - 1) := by
    rw [iterate_letter hak (by omega) (by omega), show a + (k - 1) - k = a - 1 by omega]
  have htop : (hofTauList k)^[i] [k] = k :: List.range' 1 (i - 1) ++ [i] := by
    rw [(hofTauList_iterate_self hk i).1 hik.le, List.cons_append]
    congr 1
    simpa only [Nat.add_comm 1, Nat.sub_add_cancel hi] using
      (List.range'_1_concat (s := 1) (n := i - 1))
  let v := (hofTauList k)^[i] (List.range' 1 (a - 1))
  refine ⟨k :: List.range' 1 (i - 1), v, ?_, by simp; omega, ?_⟩
  · rw [show k + i - 1 = i + (k - 1) by omega, Function.iterate_add_apply, h₀,
      ← List.singleton_append, iterate_append, htop, List.append_assoc, List.singleton_append]
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · omega
      · have hb' := (List.mem_range'_1.mp hb).2
        omega
    · apply no_mark_in_lower_letter_block hik _ _ b hb
      intro c hc
      have hc' := List.mem_range'_1.mp hc
      omega

/-- **Iterated Hofstadter functions as letter counts.** Let $k \ge 1$ and $n \ge 0$. Let $F_k$ be
the generalized Hofstadter function and $F_k^j$ its $j$-fold iterate, let $x_k[0]\,x_k[1] \cdots$
be the fixed point, beginning with $k$, of the substitution $\tau_k$ that sends $k$ to $k\,1$ and
every other letter $i$ to $i + 1$, and for a property $P$ of letters let $C_k^{(P)}(m)$ be the
number of indices $0 \le i < m$ with $P(x_k[i])$. Then $F_k^{k-1}(n) = C_k^{(=k)}(n)$;
$F_k^j(n) = C_k^{(>j)}(n)$ for every $0 \le j < k$; and $F_k^{k+i-1}(n) = C_k^{(=i)}(n+i)$ for
every $1 \le i < k$.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Proposition 4.1 (pp. 11–12) (`jis-2026-26.3.3-prop-8`). -/
public theorem hofstadterF_iterate_eq_hofCount {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (hofstadterF k)^[k - 1] n = hofCount k (· = k) n ∧
      (∀ j < k, (hofstadterF k)^[j] n = hofCount k (j < ·) n) ∧
      (∀ i, 1 ≤ i → i < k → (hofstadterF k)^[k + i - 1] n = hofCount k (· = i) (n + i)) := by
  have hL := hofL_eq_add_hofCount hk n
  refine ⟨Nat.add_left_cancel (hL.2.symm.trans hL.1), ?_, ?_⟩
  · intro j hj
    simpa only [Nat.add_zero] using
      hofstadterF_iterate_eq_hofCount_add_of_blocks (j := j) (d := 0) hk (j < ·) (fun m => by
        obtain ⟨ha, hak⟩ := letter_bounds hk m
        obtain ⟨b, v, hb, hm, hv⟩ := exists_unique_above_in_block ha hak hj
        exact ⟨[], b, v, hb, rfl, hm, hv⟩) n
  · intro i hi hik
    apply hofstadterF_iterate_eq_hofCount_add_of_blocks hk (· = i) _ n
    intro m
    obtain ⟨ha, hak⟩ := letter_bounds hk m
    obtain ⟨u, v, h, hu, hv⟩ := exists_unique_at_offset_in_block hk hi hik ha hak
    exact ⟨u, i, v, h, hu, rfl, hv⟩

/-- **The letters of $x_k$ from the increments of the iterates of $F_k$.** Let $k \ge 1$, let $F_k$
be the generalized Hofstadter function with $j$-th iterate $F_k^j$ ($F_k^0$ the identity), and
let $x_k = x_k[0]\,x_k[1] \cdots$ be the fixed point of the substitution $\tau_k$
($k \mapsto k\,1$, $i \mapsto i + 1$ for $i \ne k$). For every natural number $n$: for each $j$
with $1 \le j < k$, $x_k[n] = j$ if and only if $F_k^{j-1}(n+1) = F_k^{j-1}(n) + 1$ and
$F_k^j(n+1) = F_k^j(n)$; and $x_k[n] = k$ if and only if $F_k^{k-1}(n+1) = F_k^{k-1}(n) + 1$.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Proposition 4.4 (p. 13) (`jis-2026-26.3.3-prop-11`). -/
public theorem hofWord_eq_iff_hofstadterF_iterate_diff {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (∀ j, 1 ≤ j → j < k →
      (hofWord k n = j ↔
        (hofstadterF k)^[j - 1] (n + 1) = (hofstadterF k)^[j - 1] n + 1 ∧
          (hofstadterF k)^[j] (n + 1) = (hofstadterF k)^[j] n)) ∧
      (hofWord k n = k ↔ (hofstadterF k)^[k - 1] (n + 1) = (hofstadterF k)^[k - 1] n + 1) := by
  have count_succ (P : ℕ → Prop) [DecidablePred P] :
      hofCount k P (n + 1) = hofCount k P n + if P (hofWord k n) then 1 else 0 := by
    rw [hofCount_eq_countP k P (n + 1), prefix_succ, List.countP_append,
      ← hofCount_eq_countP k P n]
    by_cases h : P (hofWord k n) <;> simp [h]
  have h₀ := hofstadterF_iterate_eq_hofCount hk n
  have h₁ := hofstadterF_iterate_eq_hofCount hk (n + 1)
  constructor
  · intro j hj hjk
    have hj' : j - 1 < k := by omega
    rw [h₀.2.1 _ hj', h₁.2.1 _ hj', h₀.2.1 _ hjk, h₁.2.1 _ hjk,
      count_succ (j - 1 < ·), count_succ (j < ·)]
    split_ifs <;> omega
  · rw [h₀.1, h₁.1, count_succ]
    by_cases h : hofWord k n = k <;> simp [h]

end MetaMathlibExt
