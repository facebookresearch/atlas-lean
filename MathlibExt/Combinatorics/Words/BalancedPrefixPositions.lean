/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Stream.Defs
public import MathlibExt.Combinatorics.Words.EquilibriousWord
public import MathlibExt.Combinatorics.Words.FibonacciLetterPositions
public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords
import Mathlib.Data.Stream.Init

/-!
# Occurrence positions after prepending a balanced binary word

A balanced prefix of length `2 * j` shifts both occurrence ranks by `j` in a tail containing
both letters infinitely often. In particular, after such a prefix is prepended to the Fibonacci
word, the relative position at rank `n > j` is `n - j`. If the prefix is `(ab)^j`, the relative
position at ranks `1 ≤ n ≤ j` is `1`.

## References

* Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
  Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Lemma 22 (p. 12)
  and Theorem 55 (p. 25). The Fibonacci tail uses Theorem 38(c) (pp. 18–19).
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.pdf
-/

namespace MetaMathlibExt

-- Split the count immediately before tail position `m` into prefix and tail counts.
private theorem count_prepend (u : List Bool) (w : ℕ → Bool) (α : Bool) (m : ℕ) :
    Nat.count (fun i => (u ++ₛ w).get i = α) (u.length + m) =
      u.count α + Nat.count (fun i => w i = α) m := by
  induction u with
  | nil => simp only [List.length_nil, List.count_nil, Nat.zero_add, Stream'.appendStream',
      Stream'.get]
  | cons x u ih =>
    rw [List.length_cons, Nat.succ_add, Nat.count_succ']
    change Nat.count (fun i => (u ++ₛ w).get i = α) (u.length + m) +
      (if x = α then 1 else 0) = (x :: u).count α + _
    rw [ih, List.count_cons]
    by_cases h : x = α <;> simp [h, Nat.add_right_comm]

private theorem counts_of_equilibrious (u : List Bool) {k : ℕ} (hu : u.length = 2 * k)
    (hequi : IsEquilibriousWord (u.map fun x => if x then 0 else 1)) :
    u.count true = k ∧ u.count false = k := by
  let code (x : Bool) : Fin 2 := if x then 0 else 1
  have hinj : Function.Injective code := by decide
  change (u.map code).count (code true) = (u.map code).count (code false) at hequi
  rw [List.count_map_of_injective u code hinj, List.count_map_of_injective u code hinj] at hequi
  have total : u.length = u.count true + u.count false := by
    simpa [List.count_eq_countP] using List.length_eq_countP_add_countP (fun x => x) (l := u)
  omega

-- The tail occurrence keeps its letter; only its position and the count before it change.
private theorem position_prepend (u : List Bool) {w : ℕ → Bool} (α : Bool)
    (hα : {i | w i = α}.Infinite) {n : ℕ} (hn : 1 ≤ n) :
    letterPosition (u ++ₛ w) α (n + u.count α) = u.length + letterPosition w α n := by
  let j := letterPosition w α n
  have hmem : (u ++ₛ w).get (u.length + j) = α :=
    (Stream'.get_append_right j u w).trans (Nat.nth_mem_of_infinite hα (n - 1))
  have htail : Nat.count (fun i => w i = α) j = n - 1 := Nat.count_nth_of_infinite hα _
  have hrank : Nat.count (fun i => (u ++ₛ w).get i = α) (u.length + j) =
      n + u.count α - 1 := by
    rw [count_prepend, htail]
    omega
  change Nat.nth (fun i => (u ++ₛ w).get i = α) (n + u.count α - 1) = u.length + j
  rw [← hrank]
  exact Nat.nth_count hmem

/-- **Prepending an equilibrious word shifts the position functions.** Let $u$ be a finite word
over $\{a, b\}$ of length $2k$ that is equilibrious (it contains as many letters $a$ as letters
$b$), and let $w$ be an infinite binary word in which both letters occur infinitely often. For a
word $v$, write $p_{\alpha,v}(n)$ for the position (counted from $0$) of the $n$-th occurrence of
the letter $\alpha$ in $v$, and $r_v(n) = p_{b,v}(n) - p_{a,v}(n)$. Then for every $n \ge 1$ the
concatenation $uw$ satisfies $p_{a,uw}(n+k) = p_{a,w}(n) + 2k$, $p_{b,uw}(n+k) = p_{b,w}(n) + 2k$
and $r_{uw}(n+k) = r_w(n)$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Lemma 22
(`jis-2025-25.1.5-lem-22`). -/
public theorem letterPosition_prepend_equilibrious (u : List Bool) {k : ℕ}
    (hu : u.length = 2 * k) (hequi : IsEquilibriousWord (u.map fun x => if x then 0 else 1))
    {w : ℕ → Bool} (hw : BothLettersInfinite w) (n : ℕ) (hn : 1 ≤ n) :
    letterPosition (u ++ₛ w) true (n + k) = letterPosition w true n + 2 * k ∧
      letterPosition (u ++ₛ w) false (n + k) = letterPosition w false n + 2 * k ∧
      relativePosition (u ++ₛ w) (n + k) = relativePosition w n := by
  obtain ⟨ha, hb⟩ := counts_of_equilibrious u hu hequi
  have pa := position_prepend u true hw.1 hn
  have pb := position_prepend u false hw.2 hn
  rw [ha, hu, Nat.add_comm (2 * k)] at pa
  rw [hb, hu, Nat.add_comm (2 * k)] at pb
  exact ⟨pa, pb, by simp only [relativePosition, pa, pb, Int.natCast_add, add_sub_add_right_eq_sub]⟩

-- Split the prefix at the pair of rank `k + 1` and count the letters before it.
private theorem relativePosition_replicate_ab {w : Stream' Bool} {j k : ℕ} (hk : k < j) :
    relativePosition ((List.replicate j [true, false]).flatten ++ₛ w) (k + 1) = 1 := by
  let pairs (m : ℕ) := (List.replicate m [true, false]).flatten
  have hsplit : pairs j = pairs k ++ ([true, false] ++ pairs (j - (k + 1))) := by
    conv_lhs => rw [show j = k + (j - (k + 1) + 1) by omega]
    simp [pairs, List.replicate_add, List.replicate_succ]
  have hl : (pairs k).length = 2 * k := by
    simp only [pairs, List.length_flatten, List.map_replicate, List.sum_replicate_nat]
    exact Nat.mul_comm k 2
  have hcount (α : Bool) : (pairs k).count α = k := by
    have hc : [true, false].count α = 1 := by cases α <;> decide
    simp only [pairs, List.count_flatten, List.map_replicate, hc, List.sum_replicate_nat,
      Nat.mul_one]
  let t := pairs (j - (k + 1)) ++ₛ w
  let v := pairs k ++ₛ ([true, false] ++ₛ t)
  change relativePosition (pairs j ++ₛ w) (k + 1) = 1
  rw [hsplit, Stream'.append_append_stream, Stream'.append_append_stream]
  change relativePosition v (k + 1) = 1
  have h₀ : v.get (2 * k) = true := by
    simpa only [v, Nat.add_zero, hl] using
      (Stream'.get_append_right 0 (pairs k) ([true, false] ++ₛ t)).trans
        (show ([true, false] ++ₛ t).get 0 = true from rfl)
  have h₁ : v.get (2 * k + 1) = false := by
    simpa only [v, hl] using
      (Stream'.get_append_right 1 (pairs k) ([true, false] ++ₛ t)).trans
        (show ([true, false] ++ₛ t).get 1 = false from rfl)
  have hc (α : Bool) : Nat.count (fun i => v.get i = α) (2 * k) = k := by
    simpa only [v, hl, Nat.add_zero, Nat.count_zero, hcount] using
      count_prepend (pairs k) (show ℕ → Bool from [true, false] ++ₛ t) α 0
  have hb' : Nat.count (fun i => v.get i = false) (2 * k + 1) = k := by
    rw [Nat.count_succ, hc, h₀]
    simp
  change relativePosition v.get (k + 1) = 1
  rw [relativePosition_succ_eq_sub_of_count h₀ h₁ (hc true) hb']
  omega

/-- **Relative positions of the Fibonacci word with an equilibrious word prepended.** Let
$f = abaab\cdots$ be the infinite Fibonacci word with $0$ read as $a$ and $1$ as $b$, let $j \ge 0$,
let $u$ be a finite word over $\{a, b\}$ of length $2j$ in which $a$ and $b$ occur equally often
(an equilibrious word), and let $r$ be the relative position function of the concatenation $uf$.
Then $r(n) = n - j$ for all $n > j$. If moreover $u = (ab)^j$, then $r(n) = 1$ for all
$1 \le n \le j$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 55
(`jis-2025-25.1.5-thm-55`). -/
public theorem relativePosition_prepend_equilibrious_fibonacci (u : List Bool) {j : ℕ}
    (hu : u.length = 2 * j) (hequi : IsEquilibriousWord (u.map fun x => if x then 0 else 1)) :
    (∀ n, j < n → relativePosition (u ++ₛ (fun i => !fibInf i)) n = n - j) ∧
      (u = (List.replicate j [true, false]).flatten →
        ∀ n, 1 ≤ n → n ≤ j → relativePosition (u ++ₛ (fun i => !fibInf i)) n = 1) := by
  obtain ⟨ha, hb, hr⟩ := fibonacciWord_letterPosition_diff
  let f : ℕ → Bool := fun i => !fibInf i
  have hInf (α : Bool) : {i | f i = α}.Infinite := by
    classical
    intro hf
    let m := hf.toFinset.card + 1
    have hz : letterPosition f α (m + 1) = 0 := by
      rw [letterPosition, Nat.add_sub_cancel]
      exact Nat.nth_of_card_le hf (by dsimp [m]; omega)
    have hpos : 0 < letterPosition f α (m + 1) - letterPosition f α m := by
      cases α
      · rw [hb m (by dsimp [m]; omega)]
        split <;> omega
      · rw [ha m (by dsimp [m]; omega)]
        split <;> omega
    omega
  constructor
  · intro n hn
    have hm : 1 ≤ n - j := by omega
    have h := (letterPosition_prepend_equilibrious u hu hequi ⟨hInf true, hInf false⟩
      (n - j) hm).2.2
    rw [Nat.sub_add_cancel hn.le, hr _ hm] at h
    rw [← Int.ofNat_sub hn.le]
    exact h
  · rintro rfl n hn hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact relativePosition_replicate_ab (by omega)

end MetaMathlibExt
