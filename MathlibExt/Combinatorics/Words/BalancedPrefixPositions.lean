/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Stream.Defs
public import MathlibExt.Combinatorics.Words.EquilibriousWord
public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords
import Mathlib.Data.Stream.Init

/-! # Occurrence positions after prepending a balanced binary word -/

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

end MetaMathlibExt
